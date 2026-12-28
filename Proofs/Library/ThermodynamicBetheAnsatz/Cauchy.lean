import AnnalsGibbs.ClaudeTBASmoothPl
import AnnalsGibbs.ClaudeTBAHeights
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville

/-!
The second identity in (4.14) and the values on the edges of the strip (07_thermal.tex, end of
Section 4.2).  For bounded f put X(w) = 2 ∫ s(w-u) f(u) du, |Im w| < t.  Then (X(x+iy) + X(x-iy))/2 is
the convolution of f with s(x+iy) + s(x-iy), and it tends to f(x) as |y| → t, so C X = f.  A harmonic
function I in the strip with I(x,0) = 0 and ∂_y I(x,0) = π X(x) satisfies ∂_y I = π C_y X.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Smooth
open InnerProductSpace

section Kernel
variable {t : ℝ}

theorem integral_kL (ht : 0 < t) {y : ℝ} (hy : |y| < t) : ∫ x, kL t y x = 1 := by
  have h := fourier_kL ht hy 0
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_zero, Real.cosh_zero, div_one, ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem tail_alg {a C Q S t : ℝ} (ht : 0 < t) (ha : 0 < a) (hC : 0 < C) (hS : 0 < S) (h1 : S^2 ≤ Q)
    (h2 : C^2 = Q + 1) : a * C / (2 * t * (Q + a^2)) ≤ 2 * (1 + 1 / S^2) * a * (C⁻¹ / (4*t)) := by
  have hS2 : 0 < S^2 := by positivity
  have hQ : 0 < Q := hS2.trans_le h1
  have h4 : C^2 ≤ (1 + 1 / S^2) * Q := by
    have h5 : 1 ≤ 1 / S^2 * Q := by rw [one_div, inv_mul_eq_div, one_le_div hS2]; exact h1
    rw [h2]; linarith
  have e : 2 * (1 + 1 / S^2) * a * (C⁻¹ / (4*t)) = a * (1 + 1 / S^2) / (2 * t * C) := by
    field_simp; norm_num
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h6 : C^2 ≤ (1 + 1 / S^2) * (Q + a^2) := h4.trans (by
    have : 0 ≤ (1 + 1 / S^2) * a^2 := by positivity
    linarith)
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * t * a)
  linarith

/-- Away from zero the kernel vanishes with cos(πy/2t). -/
theorem kL_tail (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) : ∃ D, 0 ≤ D ∧ ∀ y, |y| < t → ∀ x, δ ≤ |x| →
    kL t y x ≤ D * Real.cos (π / (2*t) * y) * sLine t x := by
  have hc : 0 < π / (2*t) := by positivity
  have hS0 : 0 < Real.sinh (π / (2*t) * δ) := Real.sinh_pos_iff.2 (by positivity)
  refine ⟨2 * (1 + 1 / Real.sinh (π / (2*t) * δ)^2), by positivity, fun y hy x hx => ?_⟩
  have h1 : Real.sinh (π / (2*t) * δ)^2 ≤ Real.sinh (π / (2*t) * x) ^ 2 := by
    rw [← sq_abs (Real.sinh (π / (2*t) * x)), Real.abs_sinh, abs_mul, abs_of_pos hc]
    exact pow_le_pow_left₀ hS0.le (Real.sinh_le_sinh.2 (by gcongr)) 2
  rw [kL_formula ht]
  exact tail_alg ht (cos_pos_of_lt ht hy) (Real.cosh_pos _) hS0 h1 (Real.cosh_sq _)

/-- **Values on the edges**: (C_y/C) f → f as y → t, at every point of continuity of a bounded f. -/
theorem edge_limit (ht : 0 < t) {F : ℝ → ℝ} (hF : BM F) {x : ℝ} (hx : ContinuousAt F x) :
    Tendsto (fun y => cv (kL t y) F x) (𝓝[<] t) (𝓝 (F x)) := by
  obtain ⟨M, hM⟩ := hF.bdd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hcos : Tendsto (fun y => Real.cos (π / (2*t) * y)) (𝓝[<] t) (𝓝 0) := by
    have h1 : Continuous fun y => Real.cos (π / (2*t) * y) := by fun_prop
    have h2 := h1.tendsto t
    rw [show π / (2*t) * t = π / 2 by field_simp, Real.cos_pi_div_two] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hx (ε/2) (half_pos hε)
  obtain ⟨D, hD0, hD⟩ := kL_tail ht hδ
  have h3 : Tendsto (fun y => ε/2 + 2 * M * (D * Real.cos (π / (2*t) * y)) * (1/2)) (𝓝[<] t)
      (𝓝 (ε/2 + 2 * M * (D * 0) * (1/2))) :=
    tendsto_const_nhds.add (((hcos.const_mul D).const_mul (2 * M)).mul_const (1/2))
  rw [mul_zero, mul_zero, zero_mul, add_zero] at h3
  have h4 : ∀ᶠ y in 𝓝[<] t, y ∈ Ioo (-t) t := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [h3.eventually (gt_mem_nhds (by linarith : ε/2 < ε)), h4] with y h5 h6
  have hy : |y| < t := abs_lt.2 h6
  refine lt_of_le_of_lt ?_ h5
  have ik := integrable_kL ht hy
  have i1 : Integrable (fun u => kL t y u * F (x - u)) :=
    ik.mul_bdd ((hF.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) (Eventually.of_forall fun u => hM _)
  have e : cv (kL t y) F x - F x = ∫ u, kL t y u * (F (x - u) - F x) := by
    have e1 : cv (kL t y) F x = ∫ u, kL t y u * F (x - u) := by
      unfold cv
      rw [← integral_sub_left_eq_self (fun u => kL t y (x - u) * F u) volume x]
      simp only [sub_sub_cancel]
    have e2 : F x = ∫ u, kL t y u * F x := by rw [integral_mul_const, integral_kL ht hy, one_mul]
    rw [e1]
    conv_lhs => rw [e2]
    rw [← integral_sub i1 (ik.mul_const _)]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [Real.dist_eq, e]
  have hb : ∀ u, ‖kL t y u * (F (x - u) - F x)‖ ≤ ε/2 * kL t y u + 2 * M * (D * Real.cos (π / (2*t) * y)) * sLine t u := by
    intro u
    have p1 := kL_pos ht hy u
    have p2 := sLine_pos ht u
    have p3 := cos_pos_of_lt ht hy
    rw [norm_mul, Real.norm_of_nonneg p1.le, Real.norm_eq_abs]
    by_cases hu : |u| < δ
    · have h7 := hd (x := x - u) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]; exact hu)
      rw [Real.dist_eq] at h7
      have : 0 ≤ 2 * M * (D * Real.cos (π / (2*t) * y)) * sLine t u := by positivity
      nlinarith
    · have h7 := hD y hy u (not_lt.1 hu)
      have h8 : |F (x - u) - F x| ≤ 2 * M := by
        have := abs_sub (F (x - u)) (F x)
        have a1 := hM (x - u)
        have a2 := hM x
        rw [Real.norm_eq_abs] at a1 a2
        linarith
      calc kL t y u * |F (x - u) - F x| ≤ (D * Real.cos (π / (2*t) * y) * sLine t u) * (2 * M) :=
            mul_le_mul h7 h8 (abs_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith [mul_pos (half_pos hε) p1]
  have hs : Integrable (fun u => ε/2 * kL t y u + 2 * M * (D * Real.cos (π / (2*t) * y)) * sLine t u) :=
    (ik.const_mul _).add ((integrable_sLine ht).const_mul _)
  refine (norm_integral_le_of_norm_le hs (Eventually.of_forall hb)).trans ?_
  rw [integral_add (ik.const_mul _) ((integrable_sLine ht).const_mul _), integral_const_mul, integral_const_mul,
    integral_kL ht hy, integral_sLine ht, mul_one]

/-- The continuation of 2 s * f to the strip. -/
def ext (t : ℝ) (f : ℝ → ℝ) (w : ℂ) : ℂ := 2 * ∫ u : ℝ, Plane.sC (t/π) (w - u) * f u

theorem sC_real (ht : 0 < t) (v : ℝ) : Plane.sC (t/π) (v:ℂ) = (sLine t v : ℂ) := by
  have hπ := Real.pi_pos
  rw [Plane.sC_ofReal, Plane.sP_eq (by positivity), show π * (t/π) = t by field_simp]

theorem ext_real (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) : ext t f x = ((2 * cv (sLine t) f x : ℝ) : ℂ) := by
  unfold ext cv
  rw [ofReal_mul, ofReal_ofNat, ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change Plane.sC (t/π) (x - u) * f u = ((sLine t (x - u) * f u : ℝ) : ℂ)
  rw [← ofReal_sub, sC_real ht, ofReal_mul]

theorem conj_two : starRingEnd ℂ 2 = 2 := map_ofNat (starRingEnd ℂ) 2

theorem sC_conj (c : ℝ) (w : ℂ) : Plane.sC c (starRingEnd ℂ w) = starRingEnd ℂ (Plane.sC c w) := by
  unfold Plane.sC
  have e : starRingEnd ℂ w / (2*c) = starRingEnd ℂ (w / (2*c)) := by
    rw [map_div₀, map_mul, conj_two, conj_ofReal]
  have e2 : (1 / (4 * π * c) : ℂ) = ((1 / (4 * π * c) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.cosh_conj, map_mul, map_inv₀, e2, conj_ofReal]

theorem ext_conj (t : ℝ) (f : ℝ → ℝ) (w : ℂ) : ext t f (starRingEnd ℂ w) = starRingEnd ℂ (ext t f w) := by
  have e1 : starRingEnd ℂ (∫ u : ℝ, Plane.sC (t/π) (w - u) * f u) =
      ∫ u : ℝ, starRingEnd ℂ (Plane.sC (t/π) (w - u) * f u) := integral_conj.symm
  have e2 : ∀ u : ℝ, starRingEnd ℂ (Plane.sC (t/π) (w - u) * f u) = Plane.sC (t/π) (starRingEnd ℂ w - u) * f u := fun u => by
    rw [map_mul, ← sC_conj, map_sub, conj_ofReal, conj_ofReal]
  unfold ext
  rw [map_mul, e1, conj_two]
  simp only [e2]

theorem width (ht : 0 < t) : 0 < 1 / (2 * (t/π)) := by have := Real.pi_pos; positivity

/-- The bound for the kernel in a closed strip, translated. -/
theorem sC_bound (ht : 0 < t) {r : ℝ} (h0 : 0 ≤ r) (hr : r < t) {w : ℂ} (hw : |w.im| ≤ r) {R : ℝ} (hR : |w.re| ≤ R) (u : ℝ) :
    ‖Plane.sC (t/π) (w - u)‖ ≤ 1 / (4 * π * (t/π) * Real.cos (π * (r/π) / (2*(t/π)))) *
      Real.exp (1 / (2 * (t/π)) * R) * sech (1 / (2 * (t/π))) u := by
  have hπ := Real.pi_pos
  have h1 : (0:ℝ) ≤ r/π := by positivity
  have h2 : r/π < t/π := div_lt_div_of_pos_right hr hπ
  have h3 := Plane.cos_angle_pos h1 h2
  have h4 : |(w - u).im| ≤ π * (r/π) := by
    rw [show π * (r/π) = r by field_simp]; simpa using hw
  refine (Plane.sC_norm h1 h2 h4).trans ?_
  have h5 : (w - u).re = w.re - u := by simp
  rw [h5, mul_assoc _ (Real.exp _)]
  have hpos : 0 ≤ 1 / (4 * π * (t/π) * Real.cos (π * (r/π) / (2*(t/π)))) := by positivity
  refine mul_le_mul_of_nonneg_left ((sech_shift (width ht) w.re u).trans ?_) hpos
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hR (width ht).le)) (sech_pos _ _).le

theorem measurable_sC (c : ℝ) : Measurable (Plane.sC c) := by
  unfold Plane.sC
  exact measurable_const.mul ((Complex.measurable_cosh.comp (measurable_id.div_const _)).inv)

/-- Integrability of the integrand of the continuation. -/
theorem ext_int (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {w : ℂ} (hw : |w.im| < t) :
    Integrable (fun u : ℝ => Plane.sC (t/π) (w - u) * f u) := by
  obtain ⟨M, hM⟩ := hf.bdd
  have h1 : Measurable fun u : ℝ => Plane.sC (t/π) (w - u) :=
    (measurable_sC _).comp (measurable_const.sub Complex.measurable_ofReal)
  have h2 : Measurable fun u : ℝ => (f u : ℂ) := Complex.measurable_ofReal.comp hf.meas
  have hi : Integrable (fun u : ℝ => Plane.sC (t/π) (w - u)) :=
    ((integrable_sech (width ht)).const_mul _).mono' h1.aestronglyMeasurable
      (Eventually.of_forall fun u => sC_bound ht (abs_nonneg _) hw le_rfl le_rfl u)
  exact hi.mul_bdd (c := M) h2.aestronglyMeasurable (Eventually.of_forall fun u => by rw [norm_real]; exact hM u)

theorem ext_diff (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {w₀ : ℂ} (hw : |w₀.im| < t) :
    DifferentiableAt ℂ (ext t f) w₀ := by
  have hπ := Real.pi_pos
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (t - |w₀.im|) / 4 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hr : |w₀.im| + 2 * ε < t := by rw [hε]; linarith
  have hr0 : 0 ≤ |w₀.im| + 2 * ε := by positivity
  -- the disc of radius ε around a point of the disc of radius ε around w₀
  have near : ∀ {w v : ℂ}, dist w w₀ < ε → dist v w ≤ ε → |v.im| ≤ |w₀.im| + 2 * ε ∧ |v.re| ≤ |w₀.re| + 2 * ε := by
    intro w v h1 h2
    have h3 : dist v w₀ ≤ 2 * ε := by linarith [dist_triangle v w w₀]
    rw [Complex.dist_eq] at h3
    have a1 := (Complex.abs_im_le_norm (v - w₀)).trans h3
    have a2 := (Complex.abs_re_le_norm (v - w₀)).trans h3
    rw [Complex.sub_im] at a1
    rw [Complex.sub_re] at a2
    constructor
    · linarith [abs_sub_abs_le_abs_sub v.im w₀.im]
    · linarith [abs_sub_abs_le_abs_sub v.re w₀.re]
  have hdiff : ∀ (u : ℝ) {v : ℂ}, |v.im| ≤ |w₀.im| + 2 * ε → DifferentiableAt ℂ (fun w => Plane.sC (t/π) (w - u)) v := by
    intro u v hv
    have h1 : (0:ℝ) ≤ (|w₀.im| + 2 * ε)/π := by positivity
    have h2 : (|w₀.im| + 2 * ε)/π < t/π := div_lt_div_of_pos_right hr hπ
    have h3 := Plane.differentiableAt_sC h1 h2 (w := v - u) (by
      rw [show π * ((|w₀.im| + 2 * ε)/π) = |w₀.im| + 2 * ε by field_simp]; simpa using hv)
    have h4 : DifferentiableAt ℂ (fun w : ℂ => w - u) v := by fun_prop
    exact DifferentiableAt.comp (g := Plane.sC (t/π)) (f := fun w : ℂ => w - u) v h3 h4
  obtain ⟨B, hB⟩ : ∃ B, B = 1 / (4 * π * (t/π) * Real.cos (π * ((|w₀.im| + 2 * ε)/π) / (2*(t/π)))) *
      Real.exp (1 / (2 * (t/π)) * (|w₀.re| + 2 * ε)) := ⟨_, rfl⟩
  have hbd : ∀ (u : ℝ) {v : ℂ}, |v.im| ≤ |w₀.im| + 2 * ε → |v.re| ≤ |w₀.re| + 2 * ε →
      ‖Plane.sC (t/π) (v - u)‖ ≤ B * sech (1 / (2 * (t/π))) u := by
    intro u v h1 h2; rw [hB]; exact sC_bound ht hr0 hr h1 h2 u
  have hder : ∀ (u : ℝ) {w : ℂ}, dist w w₀ < ε →
      ‖deriv (fun w => Plane.sC (t/π) (w - u)) w‖ ≤ B * sech (1 / (2 * (t/π))) u / ε := by
    intro u w h1
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε0 ?_ fun v hv => ?_
    · refine DifferentiableOn.diffContOnCl fun v hv => ?_
      rw [closure_ball w hε0.ne', mem_closedBall] at hv
      exact (hdiff u (near h1 hv).1).differentiableWithinAt
    · have h2 := near h1 (mem_sphere.1 hv).le
      exact hbd u h2.1 h2.2
  have hS := integrable_sech (width ht)
  have m1 : ∀ w : ℂ, Measurable fun u : ℝ => Plane.sC (t/π) (w - u) := fun w =>
    (measurable_sC _).comp (measurable_const.sub Complex.measurable_ofReal)
  have m2 : Measurable fun u : ℝ => (f u : ℂ) := Complex.measurable_ofReal.comp hf.meas
  have m3 : Measurable fun u : ℝ => deriv (fun w => Plane.sC (t/π) (w - u)) w₀ := by
    have e : (fun u : ℝ => deriv (fun w => Plane.sC (t/π) (w - u)) w₀) = fun u : ℝ => deriv (Plane.sC (t/π)) (w₀ - u) := by
      funext u; exact deriv_comp_sub_const _ _ _
    rw [e]
    exact (measurable_deriv _).comp (measurable_const.sub Complex.measurable_ofReal)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ) (x₀ := w₀) (s := ball w₀ ε)
    (F := fun w (u : ℝ) => Plane.sC (t/π) (w - u) * f u)
    (F' := fun w (u : ℝ) => deriv (fun w => Plane.sC (t/π) (w - u)) w * f u)
    (bound := fun u => B / ε * M * sech (1 / (2 * (t/π))) u) (ball_mem_nhds w₀ hε0)
    (Eventually.of_forall fun w => ((m1 w).mul m2).aestronglyMeasurable) (ext_int ht hf hw)
    (m3.mul m2).aestronglyMeasurable
    (Eventually.of_forall fun u w h1 => by
      have a1 := hder u (mem_ball.1 h1)
      have a2 : ‖(f u : ℂ)‖ ≤ M := by rw [norm_real]; exact hM u
      rw [norm_mul]
      calc _ ≤ (B * sech (1 / (2 * (t/π))) u / ε) * M :=
            mul_le_mul a1 a2 (norm_nonneg _) ((norm_nonneg _).trans a1)
        _ = _ := by ring)
    (hS.const_mul _)
    (Eventually.of_forall fun u w h1 => by
      have h2 : |w.im| ≤ |w₀.im| + 2 * ε := (near (mem_ball.1 h1) (by rw [dist_self]; exact hε0.le)).1
      exact (hdiff u h2).hasDerivAt.mul_const _)
  exact (h.2.const_mul 2).differentiableAt

theorem sC_pair (ht : 0 < t) {y : ℝ} (hy : |y| < t) (v : ℝ) :
    Plane.sC (t/π) (v + y * I) + Plane.sC (t/π) (v - y * I) = (kL t y v : ℂ) := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := angle_lt ht hy
  have hy1 : π * (|y| / π) = |y| := by field_simp
  have h : Plane.sC (t/π) ((v:ℂ) + (|y| : ℝ) * I) + Plane.sC (t/π) ((v:ℂ) - (|y| : ℝ) * I) = (kL t y v : ℂ) := by
    unfold kL; rw [Plane.kap_eq h0 h1, hy1]
  rcases abs_choice y with e | e
  · rw [e] at h; exact h
  · rw [e, add_comm] at h
    rw [← h]; congr 2 <;> push_cast <;> ring

/-- C_y X = (C_y/C) f: the mean of the two boundary values of X at heights ± y. -/
theorem ext_pair (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {y : ℝ} (hy : |y| < t) (x : ℝ) :
    ext t f (x + y * I) + ext t f (x - y * I) = 2 * (cv (kL t y) f x : ℂ) := by
  have i1 := ext_int ht hf (w := x + y * I) (by simpa using hy)
  have i2 := ext_int ht hf (w := x - y * I) (by simpa using hy)
  unfold ext
  rw [← mul_add, ← integral_add i1 i2]
  congr 1
  unfold cv
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change Plane.sC (t/π) (x + y * I - u) * f u + Plane.sC (t/π) (x - y * I - u) * f u = ((kL t y (x - u) * f u : ℝ) : ℂ)
  rw [ofReal_mul, ← sC_pair ht hy, ← add_mul]
  congr 3 <;> push_cast <;> ring

theorem ext_re (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {y : ℝ} (hy : |y| < t) (x : ℝ) :
    (ext t f (x + y * I)).re = cv (kL t y) f x := by
  have h := ext_pair ht hf hy x
  have e : (x - y * I : ℂ) = starRingEnd ℂ (x + y * I) := by simp [sub_eq_add_neg]
  rw [e, ext_conj, Complex.add_conj] at h
  have h2 : ((2 * (ext t f (x + y * I)).re : ℝ) : ℂ) = ((2 * cv (kL t y) f x : ℝ) : ℂ) := by
    push_cast at h ⊢; exact h
  have h3 := ofReal_injective h2
  linarith

/-- **C X = f.**  The mean of the boundary values of X = 2 s * f tends to f at the edges of the strip. -/
theorem ext_edge (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {x : ℝ} (hx : ContinuousAt f x) :
    Tendsto (fun y : ℝ => (ext t f (x + y * I) + ext t f (x - y * I)) / 2) (𝓝[<] t) (𝓝 (f x : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto (f x)).comp (edge_limit ht hf hx)
  refine h.congr' ?_
  have h4 : ∀ᶠ y in 𝓝[<] t, y ∈ Ioo (-t) t := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [h4] with y hy
  rw [ext_pair ht hf (abs_lt.2 hy)]
  change ((cv (kL t y) f x : ℝ) : ℂ) = _
  ring

/-! ### Uniqueness for harmonic Cauchy data -/

/-- The open strip |Im w| < t. -/
def strip (t : ℝ) : Set ℂ := {w | |w.im| < t}

theorem strip_open (t : ℝ) : IsOpen (strip t) := isOpen_lt (by fun_prop) continuous_const

theorem strip_convex (t : ℝ) : Convex ℝ (strip t) := by
  have e : strip t = Complex.imCLM ⁻¹' (Ioo (-t) t) := by
    ext w; exact abs_lt (a := w.im) (b := t)
  rw [e]
  exact (convex_Ioo _ _).is_linear_preimage Complex.imCLM.isLinear

theorem real_mem (ht : 0 < t) (x : ℝ) : (x : ℂ) ∈ strip t := by
  change |(x:ℂ).im| < t; rwa [ofReal_im, abs_zero]

theorem mem_strip {y : ℝ} (hy : |y| < t) (x : ℝ) : (x + y * I : ℂ) ∈ strip t := by
  change |(x + y * I : ℂ).im| < t; simpa using hy

theorem hasDerivAt_vert (x y : ℝ) : HasDerivAt (fun y : ℝ => (x + y * I : ℂ)) I y := by
  have h := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x:ℂ)
  simpa using h

theorem hasDerivAt_horiz (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
  have h := (hasDerivAt_id x).ofReal_comp
  simpa using h

/-- **Uniqueness for harmonic Cauchy data.**  Let J be harmonic in the strip |Im w| < t with J(x) = 0 on
the real axis and ∂_y J(x) = π X(x) there, where X is holomorphic in the strip and real on the axis.
Then ∂_y J(x+iy) = π Re X(x+iy) in the whole strip. -/
theorem cauchy_holo (ht : 0 < t) {X : ℂ → ℂ} (hX : ∀ w ∈ strip t, DifferentiableAt ℂ X w) {r : ℝ → ℝ}
    (hr : ∀ x : ℝ, X x = r x) {J : ℂ → ℝ} (hJ : HarmonicOnNhd J (strip t)) (h0 : ∀ x : ℝ, J x = 0)
    (h1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => J (x + y * I)) (π * r x) 0) (x : ℝ) {y : ℝ} (hy : |y| < t) :
    HasDerivAt (fun y : ℝ => J (x + y * I)) (π * (X (x + y * I)).re) y := by
  have hd : ∀ w ∈ strip t, DifferentiableAt ℝ J w := fun w hw => (hJ w hw).1.differentiableAt (by norm_num)
  have hv : ∀ (x : ℝ) {y : ℝ}, |y| < t → HasDerivAt (fun y : ℝ => J (x + y * I)) (fderiv ℝ J (x + y * I) I) y :=
    fun x y hy => (hd _ (mem_strip hy x)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_vert x y)
  -- the holomorphic function ∂_x J - i ∂_y J
  set g : ℂ → ℂ := fun w => fderiv ℝ J w 1 - I * fderiv ℝ J w I with hg
  have ag : AnalyticOnNhd ℂ g (strip t) := fun w hw => HarmonicAt.analyticAt_complex_partial (hJ w hw)
  have aX : AnalyticOnNhd ℂ (fun w => -I * π * X w) (strip t) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) (strip_open t)
    exact ((hX w hw).const_mul (-I * π)).differentiableWithinAt
  have axis : ∀ x : ℝ, g x = -I * π * X x := by
    intro x
    have a1 : fderiv ℝ J x 1 = 0 := by
      have h2 := (hd _ (real_mem ht x)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_horiz x)
      have h3 : HasDerivAt (J ∘ fun x : ℝ => (x : ℂ)) 0 x := by
        have e : (J ∘ fun x : ℝ => (x : ℂ)) = fun _ => 0 := funext h0
        rw [e]; exact hasDerivAt_const x 0
      exact h2.unique h3
    have a2 : fderiv ℝ J x I = π * r x := by
      have h2 := hv x (y := 0) (by rwa [abs_zero])
      rw [ofReal_zero, zero_mul, add_zero] at h2
      exact h2.unique (h1 x)
    simp only [hg]
    rw [a1, a2, hr]
    push_cast; ring
  have key : EqOn g (fun w => -I * π * X w) (strip t) := by
    refine ag.eqOn_of_preconnected_of_frequently_eq aX (strip_convex t).isPreconnected
      (z₀ := 0) (by simpa using real_mem ht 0) ?_
    have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact fun h => hx (ofReal_eq_zero.1 h)
    exact h2.frequently (Eventually.of_forall axis).frequently
  have h2 := key (mem_strip hy x)
  have h3 := congrArg Complex.im h2
  have h4 : fderiv ℝ J (x + y * I) I = π * (X (x + y * I)).re := by
    simp only [hg] at h3
    simp at h3
    linarith
  rw [← h4]
  exact hv x hy

/-- The case X = 2 s * f: ∂_y J(x+iy) = π (κ_y * f)(x) at every height, where κ_y has the transform
cosh(yk)/cosh(tk). -/
theorem cauchy_data (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {J : ℂ → ℝ} (hJ : HarmonicOnNhd J (strip t))
    (h0 : ∀ x : ℝ, J x = 0)
    (h1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => J (x + y * I)) (π * (2 * cv (sLine t) f x)) 0)
    (x : ℝ) {y : ℝ} (hy : |y| < t) :
    HasDerivAt (fun y : ℝ => J (x + y * I)) (π * cv (kL t y) f x) y := by
  rw [← ext_re ht hf hy]
  exact cauchy_holo ht (fun w hw => ext_diff ht hf hw) (ext_real ht f) hJ h0 h1 x hy

end Kernel

#print axioms edge_limit
#print axioms ext_edge
#print axioms cauchy_holo
#print axioms cauchy_data
end XXZ.AnnalsGibbs.TBA.Smooth
