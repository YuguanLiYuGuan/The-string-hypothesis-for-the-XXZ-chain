import AnnalsGibbs.ClaudeTBACauchyPl
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
The right-hand side of (5.3) as an integral over frequencies.  If ∂_y J(x,y) = π C_{y/π} X(x) for |y| < b and J(x,0) = 0,
where X̂ decays as in (4.28), then J(x,y) = (2π)⁻¹ ∫ (π sinh(yκ)/κ) X̂(κ) e^{-iκx} dκ.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Smooth

/-! ### Primitives in the height -/

/-- sinh(yκ)/κ, equal to y at κ = 0. -/
def shc (y κ : ℝ) : ℝ := if κ = 0 then y else Real.sinh (y * κ) / κ

theorem shc_zero (κ : ℝ) : shc 0 κ = 0 := by unfold shc; split_ifs <;> simp

theorem shc_meas (y : ℝ) : Measurable (shc y) := by
  unfold shc
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem shc_cont {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) : ContinuousAt (shc y) κ := by
  have h1 : ContinuousAt (fun κ : ℝ => Real.sinh (y * κ) / κ) κ :=
    ContinuousAt.div (by fun_prop) continuousAt_id hκ
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hκ] with x hx
  exact (ite_eq_right hx).symm

theorem shc_deriv (κ y : ℝ) : HasDerivAt (fun y => shc y κ) (Real.cosh (y * κ)) y := by
  unfold shc
  by_cases h : κ = 0
  · subst h
    simp only [ite_true, mul_zero, Real.cosh_zero]
    exact hasDerivAt_id' y
  · simp only [ite_eq_right h]
    have h1 : HasDerivAt (fun y : ℝ => y * κ) κ y := by simpa using (hasDerivAt_id y).mul_const κ
    refine (h1.sinh.div_const κ).congr_deriv ?_
    field_simp

theorem shc_le {y b : ℝ} (hy : |y| ≤ b) (κ : ℝ) : |shc y κ| ≤ b * Real.cosh (b * κ) := by
  have hb : 0 ≤ b := (abs_nonneg y).trans hy
  have h1 : ∀ v ∈ Icc (-b) b, HasDerivWithinAt (fun y => shc y κ) (Real.cosh (v * κ)) (Icc (-b) b) v := fun v _ =>
    (shc_deriv κ v).hasDerivWithinAt
  have h2 : ∀ v ∈ Icc (-b) b, ‖Real.cosh (v * κ)‖ ≤ Real.cosh (b * κ) := fun v hv => by
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hv) (abs_nonneg _)
  have h3 := (convex_Icc (-b) b).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 (x := 0) (y := y)
    ⟨by linarith, hb⟩ (abs_le.1 hy)
  simp only [shc_zero, sub_zero, Real.norm_eq_abs] at h3
  refine h3.trans ?_
  rw [mul_comm b (Real.cosh (b * κ))]
  exact mul_le_mul_of_nonneg_left hy (Real.cosh_pos _).le

variable {b : ℝ} {Φ : ℝ → ℂ}

/-- (2π)⁻¹ ∫ (π sinh(yκ)/κ) Φ(κ) e^{-iκx} dκ. -/
def mulS (Φ : ℝ → ℂ) (y x : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ κ : ℝ, ((π * shc y κ : ℝ) : ℂ) * Φ κ * cexp (-(κ * x * I))

theorem Decay.mono (h : Decay b Φ) {b' : ℝ} (h0 : 0 ≤ b') (h1 : b' ≤ b) : Decay b' Φ := by
  refine ⟨h.1, h.2.mono' ?_ (Eventually.of_forall fun κ => ?_)⟩
  · have : Continuous fun κ : ℝ => Real.cosh (b' * κ) := by fun_prop
    exact this.aestronglyMeasurable.mul h.1.norm
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

theorem Decay.zero (b : ℝ) : Decay b fun _ => 0 := ⟨aestronglyMeasurable_const, by simp⟩

theorem osc_bdd {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) : Integrable fun κ : ℝ => f κ * cexp (-(κ * x * I)) := by
  have hc : Continuous fun κ : ℝ => cexp (-(κ * x * I)) := by fun_prop
  refine hf.mul_bdd (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun κ => ?_)
  have := norm_wave κ x
  rw [ofReal_im, mul_zero, Real.exp_zero] at this
  exact this.le

theorem mulS_meas (h : Decay b Φ) (y : ℝ) : AEStronglyMeasurable (fun κ : ℝ => ((π * shc y κ : ℝ) : ℂ) * Φ κ) volume :=
  (Complex.measurable_ofReal.comp ((shc_meas y).const_mul π)).aestronglyMeasurable.mul h.1

theorem mulS_int0 (h : Decay b Φ) {y : ℝ} (hy : |y| ≤ b) : Integrable fun κ : ℝ => ((π * shc y κ : ℝ) : ℂ) * Φ κ := by
  have hπ := Real.pi_pos
  refine (h.2.const_mul (π * b)).mono' (mulS_meas h y) (Eventually.of_forall fun κ => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hπ]
  calc π * |shc y κ| * ‖Φ κ‖ ≤ π * (b * Real.cosh (b * κ)) * ‖Φ κ‖ := by gcongr; exact shc_le hy κ
    _ = _ := by ring

theorem mulS_int (h : Decay b Φ) {y : ℝ} (hy : |y| ≤ b) (x : ℝ) :
    Integrable fun κ : ℝ => ((π * shc y κ : ℝ) : ℂ) * Φ κ * cexp (-(κ * x * I)) := osc_bdd (mulS_int0 h hy) x

theorem mulS_deriv (h : Decay b Φ) {y : ℝ} (hy : |y| < b) (x : ℝ) :
    HasDerivAt (fun y => mulS Φ y x) (π * mulC Φ y x) y := by
  have hπ := Real.pi_pos
  have hc : Continuous fun κ : ℝ => cexp (-(κ * x * I)) := by fun_prop
  have hcosh : Continuous fun κ : ℝ => ((π * Real.cosh (y * κ) : ℝ) : ℂ) := by fun_prop
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ) (x₀ := y) (s := Ioo (-b) b)
    (F := fun (y : ℝ) (κ : ℝ) => ((π * shc y κ : ℝ) : ℂ) * Φ κ * cexp (-(κ * x * I)))
    (F' := fun (y : ℝ) (κ : ℝ) => ((π * Real.cosh (y * κ) : ℝ) : ℂ) * Φ κ * cexp (-(κ * x * I)))
    (bound := fun κ => π * (Real.cosh (b * κ) * ‖Φ κ‖))
    (Ioo_mem_nhds (abs_lt.1 hy).1 (abs_lt.1 hy).2)
    (Eventually.of_forall fun y => (mulS_meas h y).mul hc.aestronglyMeasurable) (mulS_int h hy.le x)
    ((hcosh.aestronglyMeasurable.mul h.1).mul hc.aestronglyMeasurable)
    (Eventually.of_forall fun κ v hv => by
      have e := norm_wave κ x
      rw [ofReal_im, mul_zero, Real.exp_zero] at e
      rw [norm_mul, e, mul_one, norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hπ,
        abs_of_pos (Real.cosh_pos _), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hπ.le
      have hb : 0 ≤ b := (abs_nonneg y).trans hy.le
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_right (abs_lt.2 hv).le (abs_nonneg _)) (h.2.const_mul π)
    (Eventually.of_forall fun κ v _ => by
      have e1 := (((shc_deriv κ v).const_mul π).ofReal_comp.mul_const (Φ κ)).mul_const (cexp (-(κ * x * I)))
      exact e1)
  have h2 := h1.2.const_mul (((2 * π : ℝ) : ℂ)⁻¹)
  refine h2.congr_deriv ?_
  unfold mulC
  rw [mul_left_comm]
  congr 1
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun κ => ?_)) (integral_const_mul (π : ℂ) _)
  beta_reduce
  push_cast; ring

theorem mulS_zero (Φ : ℝ → ℂ) (x : ℝ) : mulS Φ 0 x = 0 := by
  unfold mulS
  simp only [shc_zero, mul_zero, ofReal_zero, zero_mul, integral_zero]

/-- The primitive of π C_{y/π} X which vanishes at y = 0. -/
theorem prim_eq (h : Decay b Φ) (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ)) {J : ℝ → ℝ} {x : ℝ} (h0 : J 0 = 0)
    (hd : ∀ y, |y| < b → HasDerivAt J (π * (mulC Φ y x).re) y) {y : ℝ} (hy : |y| < b) : (J y : ℂ) = mulS Φ y x := by
  have hb : 0 < b := (abs_nonneg y).trans_lt hy
  have h1 : ∀ v ∈ Ioo (-b) b, HasDerivAt (fun y => (J y : ℂ) - mulS Φ y x) 0 v := by
    intro v hv
    have hv' : |v| < b := abs_lt.2 hv
    have h2 := (hd v hv').ofReal_comp.sub (mulS_deriv h hv' x)
    refine h2.congr_deriv ?_
    have h3 := mulC_real h hs hv'.le x
    rw [ofReal_mul, h3, ofReal_re, sub_self]
  have h4 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun v hv => (h1 v hv).differentiableAt.differentiableWithinAt) (fun v hv => (h1 v hv).deriv)
    (abs_lt.1 hy : y ∈ Ioo (-b) b) (⟨by linarith, hb⟩ : (0:ℝ) ∈ Ioo (-b) b)
  beta_reduce at h4
  rw [h0, mulS_zero, ofReal_zero, sub_zero] at h4
  exact sub_eq_zero.1 h4

/-! ### Fourier inversion for an integrable function which is an inverse transform -/

section Inversion
open Plane FourierTransform

/-- If g is integrable and g(x) = (2π)⁻¹ ∫ G(κ) e^{-iκx} dκ almost everywhere, G integrable, then the transform of g
is G at every point of continuity of G. -/
theorem ft_of_inverse {g : ℝ → ℝ} {G : ℝ → ℂ} (hg : Integrable g) (hG : Integrable G)
    (h : ∀ᵐ x : ℝ, (g x : ℂ) = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ κ : ℝ, G κ * cexp (-(κ * x * I))) {q : ℝ} (hq : ContinuousAt G q) :
    ft g q = G q := by
  have hπ := Real.pi_pos
  have h2π : (2 * π) ≠ 0 := by positivity
  have hF : ∀ w : ℝ, 𝓕 G w = ∫ κ : ℝ, G κ * cexp (-(κ * ((2 * π * w : ℝ) : ℂ) * I)) := fun w => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have h1 : ∀ᵐ w : ℝ, 𝓕 G w = ((2 * π : ℝ) : ℂ) * (g (2 * π * w) : ℂ) := by
    have h2 : QuasiMeasurePreserving (fun w : ℝ => 2 * π * w) volume volume := by
      refine ⟨(measurable_const_mul (2 * π)).aemeasurable, ?_⟩
      rw [Real.map_volume_mul_left h2π]
      exact Measure.smul_absolutelyContinuous
    filter_upwards [h2.ae h] with w hw
    rw [hF, hw, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h2π), one_mul]
  have h3 : Integrable (𝓕 G) := by
    refine Integrable.congr ?_ (h1.mono fun w hw => hw.symm)
    exact ((hg.ofReal (𝕜 := ℂ)).comp_mul_left' h2π).const_mul _
  have h4 := hG.fourierInv_fourier_eq h3 hq
  rw [← h4, Real.fourierInv_eq']
  have h5 : ∫ v : ℝ, cexp (((2 * π * inner ℝ v q : ℝ) : ℂ) * I) • 𝓕 G v =
      ∫ v : ℝ, ((2 * π : ℝ) : ℂ) * (cexp (q * ((2 * π * v : ℝ) : ℂ) * I) * (g (2 * π * v) : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [h1] with v hv
    rw [hv, smul_eq_mul]
    have e0 : inner ℝ v q = q * v := by rw [RCLike.inner_apply]; simp
    rw [e0]
    have e1 : (((2 * π * (q * v) : ℝ) : ℂ) * I) = q * ((2 * π * v : ℝ) : ℂ) * I := by push_cast; ring
    rw [e1]; ring
  rw [h5, integral_const_mul]
  have h6 := Measure.integral_comp_mul_left (fun x : ℝ => cexp (q * (x : ℂ) * I) * (g x : ℂ)) (2 * π)
  rw [h6, abs_inv, abs_of_pos (by positivity : 0 < 2 * π), Complex.real_smul, ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast h2π), one_mul]
  rfl

end Inversion

#print axioms mulS_deriv
#print axioms prim_eq
#print axioms ft_of_inverse
end XXZ.AnnalsGibbs.TBA.Smooth
end
