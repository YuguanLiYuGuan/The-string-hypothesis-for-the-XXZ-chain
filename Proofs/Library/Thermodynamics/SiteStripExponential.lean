import XXZ.PhaseFourSiteStripProbe
import XXZ.PhaseFourSiteLightFixed
import XXZ.PhaseFourGAnglePotentialReal
import XXZ.PhaseFourGAngleLightLocal

/-! Step 70 fusion §1.1. On a fixed neighborhood with x ≠ 0
the two shifted source factors and every boundary denominator
are nonzero. The actual normalized product is analytic there. -/
noncomputable section
open Complex Metric Finset Filter
open scoped Real Topology
namespace XXZ.Step70.Fusion.Band
open Step33 Step37 Step37.FcWronskian Step65.Ray Step61.Site Angles.Potential
open Step61.Site.Fusion.Spin.Pass
variable {M n : ℕ} {a : ℝ} {η v z : ℂ}

theorem source_analytic (n : ℕ) (hv : v.re ≠ 0) :
    AnalyticAt ℂ (fun w => tanh w*s w^(2*n)) v ∧ tanh v*s v^(2*n) ≠ 0 := by
  refine ⟨?_,mul_ne_zero (tanh_off hv) (pow_ne_zero _ (pow_ne_zero _ (Step61.Site.Fusion.sinh_off hv)))⟩
  simp only [tanh_eq_sinh_div_cosh,s]
  exact (Complex.analyticAt_sinh.div Complex.analyticAt_cosh (Step61.Site.Fusion.cosh_off hv)).mul
    ((Complex.analyticAt_sinh.pow 2).pow _)

theorem sourcePair_analytic (M n : ℕ) (hi : η.re=0) (hv : v.re ≠ 0) :
    AnalyticAt ℂ (sourcePair M n η) v ∧ sourcePair M n η v ≠ 0 := by
  obtain ⟨hs,h₁⟩ := source_analytic n hv
  obtain ⟨ht,h₂⟩ := source_analytic n (Step61.Site.Fusion.shift_off hi hv (M+2))
  have ha : AnalyticAt ℂ (fun w => Step61.Site.Fusion.shift η w (M+2)) v :=
    analyticAt_id.add analyticAt_const
  exact ⟨hs.mul (ht.comp_of_eq ha rfl),mul_ne_zero h₁ h₂⟩

set_option maxHeartbeats 500000 in
theorem divided_analytic (d : Step65.Physical.Data n a) (M : ℕ) (r : Word n) (hv : v.re ≠ 0) :
    AnalyticAt ℂ (fun w => Step61.Site.Fusion.Spin.Pass.divided d M w r) v := by
  have h : (v+atAngle a).re ≠ 0 := by simp [Step65.Ray.pure,hv]
  obtain ⟨hs,hn⟩ := sourcePair_analytic M n (Step65.Ray.pure a) hv
  have he : AnalyticAt ℂ (fun w => w+atAngle a) v := analyticAt_id.add analyticAt_const
  exact ((analytic_probe d r (M+2) hv).mul ((analytic_probe d r M h).comp_of_eq he rfl)).div hs hn

theorem error_analytic (d : Step65.Physical.Data n a) (M : ℕ) (i : ℤ)
    (r : Word n) (hz : z.re ≠ 0) : AnalyticAt ℂ (fun w => error d M i w r) z := by
  have hs : AnalyticAt ℂ (fun w : ℂ => initial w.re a w.im i) z := by
    simp only [initial,Complex.re_add_im]
    fun_prop
  simp_rw [error_divided]
  exact (divided_analytic d M r (initial_off hz a z.im i)).comp_of_eq hs rfl

end XXZ.Step70.Fusion.Band
end

/-! Step 70 fusion §1.1 and the product in (5).
The exceptional set is chosen once for every permitted segment
and every point off the imaginary axis. -/
noncomputable section
open Real Metric Filter
open scoped Topology Classical
namespace XXZ.Step70.Fusion.Band
open Step33 Angles
attribute [local instance] period
variable {u : ℕ → ℝ} {a : ℝ}

def Small (d : ∀ n, Step65.Physical.Data n (u n)) (r : ∀ n, Word n) (a : ℝ) : Prop :=
  ∀ (z : ℂ) (i : ℤ) (M : ℕ), z.re≠0 → Allowed (score a z.im) i (i+↑(M+2:ℕ)) →
    ∃ R c : ℝ, 0<R ∧ 0<c ∧ ∀ᶠ n in atTop, ∀ w ∈ closedBall z R,
      ‖error (d n) M i w (r n)‖ ≤ exp (-c*n)

def budget (n : ℕ) := (Fintype.card (Word n):ℝ)*exp (-√(n:ℝ))

theorem retained (d : ∀ n, Step65.Physical.Data n (u n))
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) (hu : Tendsto u atTop (𝓝 a))
    (hm : ∀ n, u n ∈ Set.Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (u n)) :
    ∃ E : ∀ n, Finset (Word n), (∀ n, ((E n).card:ℝ) ≤ budget n) ∧
      ∀ r : ∀ n, Word n, (∀ᶠ n in atTop, r n ∉ E n) → Small d r a := by
  let A := fun (M : ℕ) (i : ℤ) (z : ℂ) => z.re≠0 ∧ Allowed (score a z.im) i (i+↑(M+2:ℕ))
  have hf : LocalEstimate A (fun n => error (d n)) := by
    intro z i M h
    obtain ⟨C,r,hC,hr,hr',he⟩ := local_product h.1 (representative ha hi h.2)
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
    obtain ⟨R,hR,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem hV (Complex.continuous_re.continuousAt.eventually_ne h.1))
    refine ⟨C,r,R,hC,hr,hr',hR,?_⟩
    filter_upwards [hu.eventually hU] with n hn
    constructor
    · intro l w hw
      exact (error_analytic (d n) M i l (hK hw).2).differentiableAt.differentiableWithinAt
    intro w hw
    exact hUV (a:=(u n,w)) ⟨hn,(hK (sphere_subset_closedBall hw)).1⟩ (hm n) (hi' n) n (d n)
  obtain ⟨E,hE,hE'⟩ := hf.select (fun n => sector_card (2*n) n)
  exact ⟨E,hE,fun r hr z i M hx hz => hE' r hr z i M ⟨hx,hz⟩⟩

theorem Small.product {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n}
    (h : Small d r a) {x : ℝ} (hx : x≠0) (θ : ℝ) (i : ℤ) (M : ℕ)
    (hd : Allowed (score a θ) i (i+M+2)) :
    Tendsto (fun n => line d r x θ i (M+2) n * line d r x θ (i+1) M n /
      (scale x (u n) θ i n * scale x (u n) θ (i+M+2) n)) atTop (𝓝 0) := by
  let z := (x:ℂ)+θ*Complex.I
  obtain ⟨R,c,hR,hc,he⟩ := h z i M (by simp [z,hx]) (by simpa [z,add_assoc] using hd)
  have hf : Tendsto (fun n : ℕ => exp (-c*n)) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using
      (summable_pow_mul_exp_neg_nat_mul 0 hc).tendsto_atTop_zero
  apply squeeze_zero_norm' _ hf
  filter_upwards [he] with n hn
  simpa only [z,error_line] using hn z (mem_closedBall_self hR.le)

end XXZ.Step70.Fusion.Band
end

/-! The fixed analytic factors have exponential upper and lower
bounds uniformly near a point with nonzero real part. Only the
sinh powers contribute to the normalized logarithmic limit. -/
noncomputable section
open Complex Filter
open scoped Real Topology
namespace XXZ.Step70.Fusion.Band
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Site.Fusion.Spin.Pass
open Angles.Potential
variable {z : ℂ}

def src (n : ℕ) (z : ℂ) := tanh z * s z ^ (2*n)

theorem src_log (hz : z.re ≠ 0) (n : ℕ) :
    Real.log ‖src n z‖ = Real.log ‖tanh z‖ + 2*n*Real.log ‖s z‖ := by
  have h : s z ≠ 0 := pow_ne_zero _ (Step61.Site.Fusion.sinh_off hz)
  rw [src,norm_mul,norm_pow,Real.log_mul (norm_ne_zero_iff.mpr (tanh_off hz))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr h)),Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]

theorem local_source (hz : z.re ≠ 0) :
    ∃ K : ℝ, ∀ᶠ v in 𝓝 z, ∀ n : ℕ, 0<n → LogBound n K (fun _ => src n v) v := by
  let c := fun v : ℂ => |Real.log ‖tanh v‖|+2*|Real.log ‖s v‖|
  have h : s z ≠ 0 := pow_ne_zero _ (Step61.Site.Fusion.sinh_off hz)
  have ht : ContinuousAt tanh z := by
    change ContinuousAt (fun w : ℂ => tanh w) z
    simp only [tanh_eq_sinh_div_cosh]
    exact continuous_sinh.continuousAt.div continuous_cosh.continuousAt
      (Step61.Site.Fusion.cosh_off hz)
  have hs : Continuous s := by unfold s;fun_prop
  have hc : ContinuousAt c z := (ht.norm.log (norm_ne_zero_iff.mpr (tanh_off hz))).abs.add
    (continuousAt_const.mul (hs.continuousAt.norm.log (norm_ne_zero_iff.mpr h)).abs)
  refine ⟨c z+1,?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one (c z))),continuous_re.continuousAt.eventually_ne hz]
    with v hv hw n hn
  refine ⟨analyticAt_const,(source_analytic n hw).2,?_⟩
  rw [src_log hw]
  have hh : 1≤(n:ℝ) := by exact_mod_cast hn
  refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hv.le (Nat.cast_nonneg n)))
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ))]
  unfold c
  nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (Real.log ‖tanh v‖))]

theorem src_limit {v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 z)) (hz : z.re ≠ 0) :
    Tendsto (fun n => Real.log ‖src n (v n)‖/(2*n)) atTop (𝓝 (Real.log ‖s z‖)) := by
  have h : s z ≠ 0 := pow_ne_zero _ (Step61.Site.Fusion.sinh_off hz)
  have ht : ContinuousAt tanh z := by
    change ContinuousAt (fun w : ℂ => tanh w) z
    simp only [tanh_eq_sinh_div_cosh]
    exact continuous_sinh.continuousAt.div continuous_cosh.continuousAt
      (Step61.Site.Fusion.cosh_off hz)
  have hs : Continuous s := by unfold s;fun_prop
  have hi := (ht.norm.log (norm_ne_zero_iff.mpr (tanh_off hz))).tendsto.comp hv
  have hj := (hs.continuousAt.norm.log (norm_ne_zero_iff.mpr h)).tendsto.comp hv
  have hf : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have he := (hi.div_atTop hf).add hj
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hv.eventually (continuous_re.continuousAt.eventually_ne hz),
    eventually_gt_atTop 0] with n hn hn'
  simp only [Function.comp_apply,src_log hn,add_div]
  field_simp

end XXZ.Step70.Fusion.Band
end

