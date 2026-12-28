import XXZ.PhaseFourSiteStripJoint
import XXZ.PhaseFourSiteStripCoarse

/-! Move a spectral point in the strip to the starting argument
of the same finite interval at angle u n. The positive order
M+2 and order M in the error act at these very same points. -/
noncomputable section
open Complex Filter Metric
open scoped Topology Real
namespace XXZ.Step70.Fusion.Band
open Step33 Step65.Ray Angles Angles.Potential Step61.Site Step61.Site.Fusion.Spin.Pass
variable {u : ℕ → ℝ} {a x t : ℝ} {b : Bool} {M n : ℕ} {z : ℂ}
  {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n}

def atLeft (M : ℕ) (b : Bool) (a : ℝ) (z : ℂ) :=
  Single.left (M+1) b (π*a) z.re z.im

def basePoint (M : ℕ) (b : Bool) (a : ℝ) (z : ℂ) :=
  z + ((base b-(M+2:ℝ)*(π*a):ℝ):ℂ)*I

theorem atLeft_initial (M : ℕ) (b : Bool) (a : ℝ) (z : ℂ) :
    atLeft M b a z = initial (basePoint M b a z).re a (basePoint M b a z).im 0 := by
  unfold atLeft Single.left initial
  simp [basePoint]
  ring

theorem base_inside (hx : z.re≠0) (h : Region M b a z.im) :
    inside a M 0 (basePoint M b a z) := by
  refine ⟨by simp [basePoint,hx],b,0,?_⟩
  have he : offset M b 0 0 a (basePoint M b a z).im = z.im := by
    simp [offset,middle,azimuth,basePoint]
    ring
  rwa [InStrip,he]

theorem Both.half (h : Both d r a) (hu : Tendsto u atTop (𝓝 a))
    (hx : z.re≠0) (ht : Region M b a z.im) :
    ∃ R : ℝ, 0<R ∧ ∀ᶠ n in atTop, ∀ w ∈ ball z R,
      ‖error (d n) M 0 (basePoint M b (u n) w) (r n)‖ ≤ 1/2 := by
  obtain ⟨R,c,hR,hc,he⟩ := h.1 _ _ _ (base_inside hx ht)
  have hh : Tendsto (fun n => basePoint M b (u n) z) atTop (𝓝 (basePoint M b a z)) := by
    exact (show Continuous (fun a => basePoint M b a z) by unfold basePoint;fun_prop).continuousAt.tendsto.comp hu
  have hf : Tendsto (fun n : ℕ => Real.exp (-c*n)) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using (Real.summable_pow_mul_exp_neg_nat_mul 0 hc).tendsto_atTop_zero
  refine ⟨R/2,half_pos hR,?_⟩
  filter_upwards [he,hh.eventually (ball_mem_nhds _ (half_pos hR)),
    hf.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hz hs w hw
  refine (hn _ (mem_closedBall.mpr ?_)).trans hs.le
  have he' : dist (basePoint M b (u n) w) (basePoint M b (u n) z)=dist w z := by
    simp [basePoint,dist_eq_norm]
  linarith [dist_triangle (basePoint M b (u n) w) (basePoint M b (u n) z)
    (basePoint M b a z),mem_ball.mp hw,hz]

theorem inversion (d : Step65.Physical.Data n a) (r : Word n)
    (hm : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) (M : ℕ) (b : Bool) (hz : z.re ≠ 0) :
    let v := atLeft M b a z
    probe d r (M+1) v * probe d r (M+1) (v+atAngle a) /
        sourcePair M n (atAngle a) v - 1 =
      error d M 0 (basePoint M b a z) r := by
  dsimp only
  rw [error_divided,←atLeft_initial]
  let v := atLeft M b a z
  have hv : v.re ≠ 0 := by simp [v,atLeft,Single.left,hz]
  have hv' : (v+atAngle a).re ≠ 0 := by simp [Step65.Ray.pure,hv]
  have hs := (sourcePair_analytic M n (Step65.Ray.pure a) hv).2
  rw [←div_self hs,←sub_div,Step61.Site.Fusion.Spin.Pass.divided]
  congr 1
  have hw := Step65.Det.EvalAt.homogeneous (d.coordinates r)
    ((Step65.Det.real_frame d.frame (parameter a).symm).2 r).ne
  rw [probe_eval d hm hi r _ hv,probe_eval d hm hi r _ hv',
      probe_eval d hm hi r (M+2) hv,probe_eval d hm hi r M hv']
  exact Step61.Site.Fusion.rhs_product (pivots n hm hi).sinh_ne (Step65.Ray.pure a) hv hw M

end XXZ.Step70.Fusion.Band
end

/-! Step 69 §7. The estimate for the product and the rough
upper estimate on the two factors exclude zeros and bound the
logarithmic modulus on small disks, uniformly in the length. -/
noncomputable section
open Complex Filter Metric
open scoped Topology Real
namespace XXZ.Step70.Fusion.Band
open Step33 Step65.Ray Angles Angles.Potential Step61.Site Step61.Site.Fusion.Spin.Pass
variable {u : ℕ → ℝ} {a x t : ℝ} {b : Bool} {M n : ℕ} {z : ℂ}
  {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n}

theorem sourceWindow (hz : z.re ≠ 0) (a : ℝ) (M : ℕ) :
    ∃ K : ℝ, ∀ᶠ p : ℝ × ℂ in 𝓝 (a,z), ∀ n : ℕ, 0<n →
      LogBound n K (fun _ => sourcePair M n (atAngle p.1) p.2) p.2 := by
  let v := fun p : ℝ × ℂ => Step61.Site.Fusion.shift (atAngle p.1) p.2 (M+2)
  have hc : Continuous v := by unfold v Step61.Site.Fusion.shift atAngle;fun_prop
  obtain ⟨K,hK⟩ := local_source hz
  obtain ⟨J,hJ⟩ := local_source (Step61.Site.Fusion.shift_off (Step65.Ray.pure a) hz (M+2))
  refine ⟨K+J,?_⟩
  filter_upwards [(continuous_snd.tendsto (a,z)).eventually hK,
    (hc.tendsto (a,z)).eventually hJ] with p hp hq n hn
  have h : LogBound n J (fun _ => src n (v p)) p.2 :=
    ⟨analyticAt_const,(hq n hn).ne,(hq n hn).bound⟩
  exact (hp n hn).mul h

theorem left_analytic (a : ℝ) (M : ℕ) (b : Bool) (z : ℂ) : AnalyticAt ℂ (atLeft M b a) z := by
  have h : atLeft M b a = fun z : ℂ =>
      (z + base b*I - ((M:ℂ)+1+1)*((π*a:ℝ)*I))/2 := by
    funext w
    unfold atLeft Single.left
    push_cast
    conv_rhs => rw [← w.re_add_im]
    ring
  rw [h]
  exact ((analyticAt_id.add analyticAt_const).sub analyticAt_const).div analyticAt_const two_ne_zero

theorem Both.regular (h : Both d r a) (hu : Tendsto u atTop (𝓝 a))
    (hm : ∀ n, u n ∈ Set.Ioo (0:ℝ) 1) (hi : ∀ n, Irrational (u n)) (M : ℕ) (b : Bool) (x : ℝ) :
    Single.Regular (centered (M+1) b d r) (part M b a x) := by
  intro z hz
  have hx : z.re≠0 := right_ne_zero_of_mul hz.1.ne'
  obtain ⟨R,hR,hE⟩ := h.half hu hx hz.2
  let f := fun p : ℝ × ℂ => atLeft M b p.1 p.2
  have hc : Continuous f := by unfold f atLeft Single.left;fun_prop
  have hf : (f (a,z)).re≠0 := by simp [f,atLeft,Single.left,hx]
  obtain ⟨K,hK⟩ := sourceWindow hf a M
  let l := |(f (a,z)).re|/2
  let L := |(f (a,z)).re|+1
  have hl : 0<l := half_pos (abs_pos.mpr hf)
  have hL : 0<L := by unfold L;positivity
  obtain ⟨C,hC,hb⟩ := Step70.Fusion.probe_bound (M+1) hl hL.le
  have ho := (continuous_re.comp hc).abs.tendsto (a,z)
  have he : ∀ᶠ p : ℝ × ℂ in 𝓝 (a,z),
      p.2.re ≠ 0 ∧ l < |(f p).re| ∧ |(f p).re|<L ∧ ∀ n : ℕ, 0<n →
      LogBound n K (fun _ => sourcePair M n (atAngle p.1) (f p)) (f p) :=
    (((continuous_re.comp continuous_snd).continuousAt (x:=(a,z))).eventually_ne hx).and
      ((ho.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hf)))).and
      ((ho.eventually (gt_mem_nhds (lt_add_one _))).and
      (((continuous_fst.prodMk hc).tendsto (a,z)).eventually hK)))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (ball_mem_nhds z hR))
  refine ⟨C+|K|+1,ρ,hρ,?_⟩
  filter_upwards [hu.eventually hU,hE,eventually_gt_atTop 0] with n hn hh hp
  intro w hw
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hUV (a:=(u n,w)) ⟨hn,(hsub hw).1⟩
  let v := f (u n,w)
  have hv : v.re≠0 := abs_pos.mp (hl.trans h₁)
  have hr : (v+atAngle (u n)).re=v.re := by simp [Step65.Ray.pure]
  have hs : LogBound n K (fun _ => sourcePair M n (atAngle (u n)) v) w :=
    ⟨analyticAt_const,(h₃ n hp).ne,(h₃ n hp).bound⟩
  have ha : AnalyticAt ℂ (centered (M+1) b d r n) w :=
    (analytic_probe (d n) (r n) (M+1) hv).comp_of_eq (left_analytic (u n) M b w) rfl
  refine logBound_of_product (g:=fun _ => probe (d n) (r n) (M+1) (v+atAngle (u n))) hp ha
    (hb hp (d n) (r n) v h₁.le h₂.le)
    (hb hp (d n) (r n) (v+atAngle (u n)) (by rw [hr];exact h₁.le) (by rw [hr];exact h₂.le)) hs ?_
  exact (congrArg norm (inversion (d n) (r n) (hm n) (hi n) M b h₀)).trans_le (hh _ (hsub hw).2)

end XXZ.Step70.Fusion.Band
end

/-! Step 69 §7. The two probes on the central horizontal line
are complex conjugates. Their arguments differ by one move,
up to the same integral period as the shifted source term. -/
noncomputable section
open Complex Filter Metric
open scoped Topology Real ComplexConjugate
namespace XXZ.Step70.Fusion.Band
open Step33 Step37 Step37.FcWronskian Step65.Ray Angles.Potential Step61.Site Step61.Site.Fusion.Spin.Pass
variable {u : ℕ → ℝ} {a x : ℝ} {b : Bool} {M n : ℕ} {v : ℂ}
  {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n}

theorem center_shift (M : ℕ) (b : Bool) (a x : ℝ) :
    let v := atLeft M b a x
    v + ((M+1:ℕ):ℂ)*atAngle a + atAngle a = conj v + base b*I := by
  dsimp only [atLeft,Single.left,atAngle]
  simp only [ofReal_re,ofReal_im,add_zero,map_div₀,map_add,map_sub,map_mul,map_ofNat,
    conj_ofReal,conj_I,map_one,map_natCast]
  push_cast
  ring

theorem center_probe (d : Step65.Physical.Data n a) (r : Word n)
    (hm : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) (M : ℕ) (b : Bool) (hx : x≠0) :
    let v := atLeft M b a x
    probe d r (M+1) (v+atAngle a) = conj (probe d r (M+1) v) := by
  dsimp only
  let v := atLeft M b a x
  have hv : v.re≠0 := by simp [v,atLeft,Single.left,hx]
  have hr : (conj v-((M+1:ℕ):ℂ)*atAngle a).re ≠ 0 := by simp [Step65.Ray.pure,hv]
  have he : v+atAngle a = (conj v-((M+1:ℕ):ℂ)*atAngle a)+base b*I := by
    linear_combination center_shift M b a x
  rw [probe_conj d hm hi r (M+1) hv,he]
  cases b
  · simp [base]
  simpa [base] using probe_period d hm hi r (M+1) hr 1

theorem center_source (M n : ℕ) (b : Bool) (a x : ℝ) :
    let v := atLeft M b a x
    sourcePair M n (atAngle a) v = src n v * conj (src n v) := by
  dsimp only
  let v := atLeft M b a x
  have he : Step61.Site.Fusion.shift (atAngle a) v (M+2) = conj v+base b*I := by
    unfold Step61.Site.Fusion.shift
    have h := center_shift M b a x
    dsimp only at h
    push_cast at h ⊢
    linear_combination h
  have hp : src n (conj v+base b*I) = src n (conj v) := by
    cases b
    · simp [base]
    exact Step61.Site.Fusion.source_periodic n _
  change src n v * src n (Step61.Site.Fusion.shift (atAngle a) v (M+2)) = _
  rw [he,hp]
  simp [v,src,s,tanh_eq_sinh_div_cosh,sinh_conj,cosh_conj]

theorem center_value (M : ℕ) (b : Bool) (a x : ℝ) :
    Real.log ‖s (atLeft M b a x)‖ = Single.predicted (M+1) b (π*a) x := by
  have h : s (atLeft M b a x) = Single.driver b (-((((M+1:ℕ):ℝ)+1)*(π*a))) x := by
    unfold s atLeft Single.left Single.driver
    simp only [ofReal_re,ofReal_im,add_zero]
    push_cast
    ring
  rw [h,Single.norm_driver,Single.predicted_real]
  simp [Single.center]


theorem half_value {f g : ℂ} (hh : ‖f*conj f/(g*conj g)-1‖≤1/2) (hn : 0<n) :
    |Real.log ‖f‖/(2*n)-Real.log ‖g‖/(2*n)|≤1/(4*n) := by
  obtain ⟨hu,h⟩ := norm_ratio_log hh
  have hf : ‖f‖≠0 := norm_ne_zero_iff.mpr (fun he => hu (by simp [he]))
  have hg : ‖g‖≠0 := norm_ne_zero_iff.mpr (fun he => hu (by simp [he]))
  rw [norm_div,norm_mul,norm_mul,norm_conj,norm_conj,
    Real.log_div (mul_ne_zero hf hf) (mul_ne_zero hg hg),Real.log_mul hf hf,Real.log_mul hg hg] at h
  rw [←sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*n),
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show Real.log ‖f‖ + Real.log ‖f‖ - (Real.log ‖g‖ + Real.log ‖g‖) =
      2*(Real.log ‖f‖-Real.log ‖g‖) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]

theorem Both.center (h : Both d r a) (hu : Tendsto u atTop (𝓝 a))
    (hm : ∀ n, u n ∈ Set.Ioo (0:ℝ) 1) (hi : ∀ n, Irrational (u n))
    (hx : x ≠ 0) (ht : Region M b a 0) :
    Tendsto (fun n => Single.values (centered (M+1) b d r) n x)
      atTop (𝓝 (Single.predicted (M+1) b (π*a) x)) := by
  have hv : Tendsto (fun n => atLeft M b (u n) x) atTop (𝓝 (atLeft M b a x)) :=
    (show Continuous (fun a => atLeft M b a x) by unfold atLeft Single.left;fun_prop).continuousAt.tendsto.comp hu
  have he := src_limit hv (by simp [atLeft,Single.left,hx])
  rw [center_value] at he
  obtain ⟨R,hR,hE⟩ := h.half hu (show (x:ℂ).re≠0 by simpa using hx) (by simpa using ht : Region M b a (x:ℂ).im)
  have hf : Tendsto (fun n : ℕ => 1/(4*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hs : Tendsto (fun n => Single.values (centered (M+1) b d r) n x -
      Real.log ‖src n (atLeft M b (u n) x)‖/(2*n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hf
    filter_upwards [hE,eventually_gt_atTop 0] with n hn hn'
    have hh := hn _ (mem_ball_self hR)
    rw [←inversion (d n) (r n) (hm n) (hi n) M b (by simpa using hx : (x:ℂ).re≠0),
      center_probe (d n) (r n) (hm n) (hi n) M b hx,center_source] at hh
    rw [Real.norm_eq_abs]
    exact half_value hh hn'
  simpa using hs.add he

end XXZ.Step70.Fusion.Band
end


