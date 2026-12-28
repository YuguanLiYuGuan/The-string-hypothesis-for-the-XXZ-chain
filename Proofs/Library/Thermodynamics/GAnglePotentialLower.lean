import XXZ.PhaseFourGAnglePotentialData
import XXZ.PhaseFourGAngleLightSchwarz
import XXZ.PhaseFourSiteStripPeriod
import XXZ.PhaseFourGAnglePotentialTransfer
import XXZ.PhaseFourSiteStripCoarse

/-! Step 70, step70_fusion.md §§2,7.
Apply a local bound on the error in the fusion identity at the
three pairs of endpoints in the extended segment. Compactness
gives one radius for the interval of centers. An adjacent pair
has zero error by the homogeneous Wronskian. -/
noncomputable section
open Set Filter Metric Real Polynomial
open scoped Topology
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray
open Harmonic Fusion Contour
attribute [local instance] XXZ.Step70.Harmonic.period

variable {β : ℕ → ℝ} {α a l L : ℝ} {b e m n : ℕ} {t : Contour.Extension α}

theorem allowed_of_endpoints (h : Endpoints t.H b e) :
    Allowed (score α (base t α 0)) b e := by
  refine ⟨by exact_mod_cast h.ordered,?_⟩
  intro k hl hr
  obtain ⟨k,rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat,by omega⟩
  obtain ⟨h1,h2⟩ := h.dominates k (by omega) (by omega)
  rw [score_eq_pi_sub_H,score_eq_pi_sub_H,score_eq_pi_sub_H]
  exact ⟨sub_lt_sub_left h1 _,sub_lt_sub_left h2 _⟩

theorem probe_zero (s : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (j : Word n) {v : ℂ} (hv : v.re ≠ 0) :
    probe s j 0 v = Complex.tanh v * Step37.FcWronskian.s v^(2*n) := by
  have hw : site n (Complex.cosh (atAngle a)) (s.w j) = X^(2*n) :=
    Step65.Det.EvalAt.homogeneous (s.coordinates j)
      ((Step65.Det.real_frame s.frame (parameter a).symm).2 j).ne
  have hs := (pivots n ha hi).sinh_ne
  have he : Step61.Site.Fusion.rhs (atAngle a) v (s.w j) (0+1) =
      Step61.Site.Fusion.pair (atAngle a) v (s.w j) 0 (0+1) := by
    simpa only [Step61.Site.Fusion.shift_zero,Nat.zero_add] using
      Step61.Site.Fusion.rhs_pair (atAngle a) v (s.w j) 0 (0+1)
  rw [probe_eval s ha hi j 0 hv,he,
    Step61.Site.Fusion.pair_source hs (Step65.Ray.pure _) hv hw,
    Step61.Site.Fusion.shift_zero,mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hs)]

def productError (t : Contour.Extension α) (s : Step65.Physical.Data n a)
    (j : Word n) (b e : ℕ) (z : ℂ) :=
  transferSum t s j b e z * transferSum t s j (b+1) (e+1) z /
    (sites t n (Q n (s.w j)) a b z * sites t n (Q n (s.w j)) a e z) - 1

theorem error_adjacent (s : Step65.Physical.Data n a) (ha : a ∈ Ioo (0:ℝ) 1)
    (hi : Irrational a) (j : Word n) {z : ℂ} (hz : z.re ≠ 0) (b : ℕ) :
    productError t s j b (b+1) z = 0 := by
  have h0 (i : ℕ) : transferSum t s j i (i+1) z = sites t n (Q n (s.w j)) a i z := by
    rw [transferSum,show i+1-i-1 = 0 by omega,probe_zero s ha hi j (edgeArg_off hz _ _ _)]
    exact (physical_h_coe n (Q n (s.w j)) z.re a (z.im+Phase.evalAngle t a 0) i).symm
  have h1 (i : ℕ) : sites t n (Q n (s.w j)) a i z ≠ 0 := source_ne hz _ _
  rw [productError,h0,h0,div_self (mul_ne_zero (h1 _) (h1 _)),sub_self]

variable (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

def LocalError (α : ℝ) : Prop :=
  ∀ (z : ℂ) (i : ℤ) (m : ℕ), z.re ≠ 0 →
    Allowed (score α z.im) i (i+m+2) →
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ y ∈ closedBall z R,
      ‖Fusion.Band.error (d n) m i y (w n)‖ ≤ exp (-c*n)

theorem error_identity {z : ℂ} (hz : z.re ≠ 0)
    (hm : β n ∈ Ioo (0:ℝ) 1) (hi : Irrational (β n)) (t : Contour.Extension α) (b m : ℕ) :
    productError t (d n) (w n) b (b+m+2) z =
      Fusion.Band.error (d n) m b (z+Phase.evalAngle t (β n) 0*Complex.I) (w n) := by
  let θ := z.im+Phase.evalAngle t (β n) 0
  have he : z+Phase.evalAngle t (β n) 0*Complex.I = (z.re:ℂ)+θ*Complex.I := by
    unfold θ
    rw [Complex.ofReal_add,add_mul,←add_assoc,Complex.re_add_im]
  have hv (i : ℕ) : sites t n (Q n ((d n).w (w n))) (β n) i z =
      Fusion.scale z.re (β n) θ i n := physical_h_coe _ _ _ _ _ _
  have hn (i : ℤ) : Fusion.scale z.re (β n) θ i n ≠ 0 := by
    rw [Fusion.scale,←physical_h_coe n (Q n ((d n).w (w n))),physical_h]
    exact source_ne hz _ _
  rw [he,Fusion.Band.error_line d w,←line_product d w _ _ _ _ n hz hm hi,productError,hv,hv,
    transferSum,transferSum,show b+m+2-b-1 = m+1 by omega,
    show b+m+2+1-(b+1)-1 = m+1 by omega]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  rw [sub_div,div_self (mul_ne_zero (hn _) (hn _))]
  rfl

theorem uniform_product (hβ : Tendsto β atTop (𝓝 α))
    (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1) (hi : ∀ n, Irrational (β n))
    (hf : LocalError d w α) (hl : 0 < l) (L : ℝ) (h : Endpoints t.H b e) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc l L, ∀ z ∈ ball (x:ℂ) R,
      ‖productError t (d n) (w n) b e z‖ ≤ Phase.fusionError n := by
  apply compact_tube isCompact_Icc
  intro x hx
  have hx' := hl.trans_le hx.1
  have hz0 : ∀ z ∈ ball (x:ℂ) (x/2), z.re ≠ 0 := by
    intro z hz
    have hb := (Complex.abs_re_le_norm (z-(x:ℂ))).trans_lt
      (by rwa [←dist_eq_norm] : ‖z-(x:ℂ)‖ < x/2)
    rw [Complex.sub_re,Complex.ofReal_re,abs_lt] at hb
    linarith
  by_cases he : e = b+1
  · subst e
    refine ⟨x/2,half_pos hx',Eventually.of_forall fun n z hz => ?_⟩
    rw [error_adjacent _ (hm n) (hi n) _ (hz0 z hz),norm_zero]
    exact (exp_pos _).le
  have hb := h.ordered
  obtain ⟨m,rfl⟩ : ∃ m, e = b+m+2 := ⟨e-b-2,by omega⟩
  let θ := Phase.evalAngle t α 0
  let p : ℂ := x+θ*Complex.I
  have han : Allowed (score α p.im) b ((b:ℤ)+m+2) := by
    simpa [p,θ,base] using allowed_of_endpoints h
  obtain ⟨r,c,hr,hc,hf'⟩ := hf p b m (by simp [p,hx'.ne']) han
  have hc' : Continuous (fun a => Phase.evalAngle t a 0) := by unfold Phase.evalAngle;fun_prop
  have ht : Tendsto (fun n => Phase.evalAngle t (β n) 0) atTop (𝓝 θ) := (hc'.tendsto _).comp hβ
  refine ⟨min (x/2) (r/2),lt_min (half_pos hx') (half_pos hr),?_⟩
  filter_upwards [hf',exp_le_fusionError hc,Metric.tendsto_nhds.mp ht _ (half_pos hr)]
    with n hn h1 h2 z hz
  obtain ⟨hz,hz'⟩ := lt_min_iff.mp (mem_ball.mp hz)
  rw [error_identity d w (hz0 z hz) (hm n) (hi n)]
  refine (hn _ (mem_closedBall.mpr ?_)).trans h1
  apply (dist_triangle _ ((x:ℂ)+Phase.evalAngle t (β n) 0*Complex.I) _).trans
  unfold p
  rw [dist_add_right,dist_add_left,dist_eq_norm (Phase.evalAngle t (β n) 0 * Complex.I),
    ←sub_mul,norm_mul,Complex.norm_I,mul_one,←Complex.ofReal_sub,Complex.norm_real,←dist_eq_norm]
  linarith

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §2.
First bound both factors of each adjacent product. The error bound
keeps the product away from zero, while each factor individually
has an exponential upper estimate. Apply this argument on a fixed
tube over the real interval. -/
noncomputable section
open Set Filter Metric Real Polynomial
open scoped Topology ComplexConjugate
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray
open Harmonic Fusion Contour
attribute [local instance] XXZ.Step70.Harmonic.period

variable {β : ℕ → ℝ} {α a l L : ℝ} {b e n : ℕ} {t : Contour.Extension α}

theorem site_logBound (hl : 0 < l) (L : ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ n : ℕ in atTop, ∀ (t : Contour.Extension α) (a : ℝ) (P : ℂ[X])
      (i : ℕ) (z : ℂ), z.re ∈ Icc l L → LogBound n H (sites t n P a i) z := by
  let K := Icc l L ×ˢ (univ : Set CircleAngle)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hc : ContinuousOn (fun p : Cylinder => log ((cosh p.1-cos ‖p.2‖)/2)) K := by
    apply ContinuousOn.log (by fun_prop)
    intro p hp
    exact (half_pos (sub_pos.mpr ((cos_le_one _).trans_lt
      (one_lt_cosh.mpr (hl.trans_le hp.1.1).ne')))).ne'
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨2*(|B|+1),by positivity,?_⟩
  filter_upwards [source_uniform (M:=L) hl one_pos,eventually_gt_atTop 0]
    with n hn hn' t a P i z hz
  let θ := base t a z.im + (i:ℤ) • turn a
  have he : z.re ≠ 0 := (hl.trans_le hz.1).ne'
  refine ⟨sites_analytic t n P a i he,source_ne he n θ,?_⟩
  change |log ‖source n z.re θ‖| ≤ _
  have h1 := hn z.re hz θ
  have h2 : |log ((cosh z.re-cos ‖θ‖)/2)| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB (z.re,θ) ⟨hz,mem_univ _⟩
  have h3 : |rlog n (source n z.re θ)| ≤ |B|+1 := by
    rw [abs_lt] at h1
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [le_abs_self B]
  rw [rlog,abs_div,abs_of_pos (by positivity : 0 < 2*(n:ℝ)),
    div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))] at h3
  exact h3.trans_eq (by ring)

theorem tube_mem (hl : 0 < l) {x : ℝ} (hx : x ∈ Icc l L)
    {z : ℂ} (hz : z ∈ ball (x:ℂ) (l/2)) : z.re ∈ Icc (l/2) (L+l) := by
  have hb := (Complex.abs_re_le_norm (z-(x:ℂ))).trans_lt
    (show ‖z-(x:ℂ)‖ < l/2 by rw [←dist_eq_norm];exact hz)
  rw [Complex.sub_re,Complex.ofReal_re,abs_lt] at hb
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem both_transfer_bounds (hl : 0 < l) (hL : l ≤ L) (b e : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ}, 0 < n → ∀ {a : ℝ} (s : Step65.Physical.Data n a)
      (w : Word n) (z : ℂ), z.re ∈ Icc l L →
      ‖transferSum t s w b e z‖ ≤ exp (K*n) ∧
      ‖transferSum t s w (b+1) (e+1) z‖ ≤ exp (K*n) := by
  obtain ⟨K,hK,hb⟩ := probe_bound (e-b-1) (half_pos hl) (half_pos (hl.trans_le hL)).le
  refine ⟨K,hK,?_⟩
  intro n hn a s w z hz
  have hx (i : ℕ) : |(edgeArg t a i z).re| = z.re/2 := by
    rw [edgeArg_eq]
    simp [Complex.div_ofNat_re,abs_of_pos (hl.trans_le hz.1),abs_div]
  have h (i : ℕ) := hb hn s w (edgeArg t a i z)
    (by rw [hx];linarith [hz.1]) (by rw [hx];linarith [hz.2])
  unfold transferSum
  rw [show e+1-(b+1)-1 = e-b-1 by omega]
  exact ⟨h _,h _⟩

structure PairEstimate (t : Contour.Extension α) (s : Step65.Physical.Data n a)
    (w : Word n) (b e : ℕ) (K : ℝ) (z : ℂ) : Prop where
  left : LogBound n K (transferSum t s w b e) z
  right : LogBound n K (transferSum t s w (b+1) (e+1)) z
  first : LogBound n K (sites t n (Q n (s.w w)) a b) z
  last : LogBound n K (sites t n (Q n (s.w w)) a e) z
  error : ‖productError t s w b e z‖ ≤ Phase.fusionError n

variable (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

theorem pair_estimate (hβ : Tendsto β atTop (𝓝 α))
    (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1) (hi : ∀ n, Irrational (β n))
    (hf : LocalError d w α) (hl : 0 < l) (hL : l ≤ L) (h : Endpoints t.H b e) :
    ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc l L, ∀ z ∈ ball (x:ℂ) R,
      PairEstimate t (d n) (w n) b e K z := by
  obtain ⟨r,hr,hp⟩ := uniform_product d w hβ hm hi hf hl L h
  obtain ⟨H,hH,hs⟩ := site_logBound (α:=α) (half_pos hl) (L+l)
  obtain ⟨K,hK,hb⟩ := both_transfer_bounds (t:=t) (half_pos hl)
    (show l/2 ≤ L+l by linarith) b e
  have h1 : Tendsto (fun n : ℕ => Assignment.minRadius n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using Assignment.minRadius_power_limit 0
  refine ⟨min r (l/2),K+|H+H|+1,lt_min hr (half_pos hl),by positivity,?_⟩
  filter_upwards [hp,hs,Phase.fusionError_le,h1.eventually_le_const (half_pos one_pos),
    eventually_gt_atTop 0] with n hn hsite hsmall herr hn' x hx z hz
  obtain ⟨hz1,hz2⟩ := lt_min_iff.mp (mem_ball.mp hz)
  have hx' := tube_mem hl hx (mem_ball.mpr hz2)
  have h0 := ((half_pos hl).trans_le hx'.1).ne'
  have h₁ := hsite t (β n) (Q n ((d n).w (w n))) b z hx'
  have h₂ := hsite t (β n) (Q n ((d n).w (w n))) e z hx'
  have hh : H ≤ K+|H+H|+1 := by linarith [le_abs_self (H+H)]
  have he := hn x hx z (mem_ball.mpr hz1)
  have hg := he.trans (hsmall.trans herr)
  obtain ⟨hu,hv⟩ := hb hn' (d n) (w n) z hx'
  refine ⟨logBound_of_product hn' (transferSum_analytic _ _ _ _ _ h0) hu hv (h₁.mul h₂) hg,
    logBound_of_product hn' (transferSum_analytic _ _ _ _ _ h0) hv hu (h₁.mul h₂) ?_,
    h₁.mono hh,h₂.mono hh,he⟩
  rw [mul_comm (transferSum t (d n) (w n) (b+1) (e+1) z)]
  exact hg

end XXZ.Step70.Angles.Potential
end
