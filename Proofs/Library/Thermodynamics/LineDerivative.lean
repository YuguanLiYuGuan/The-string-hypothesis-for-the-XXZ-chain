import XXZ.PhaseFourLinePotential

/-! Differentiate the integrated kernel before taking any angular limits.
The bound π² is independent of the distance to a fixed angle. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles

variable (f : ℝ →ᵇ ℝ) (y : ℝ) {A : ℝ}

lemma abs_integral (hA : |A| < 1) : (∫ x, ‖densityKernel A x‖) = |A| := by
  have he : ∀ B : ℝ, 0 ≤ B → |B| < 1 → ∀ x, ‖densityKernel B x‖ = densityKernel B x := by
    intro B h h' x
    apply Real.norm_of_nonneg
    rcases h.eq_or_lt with h0|h0
    · simp [←h0,densityKernel]
    · exact (densityKernel_pos ⟨h0,(le_abs_self B).trans_lt h'⟩ x).le
  rcases le_total 0 A with ha|ha
  · simp_rw [he A ha hA,densityKernel_integral hA,abs_of_nonneg ha]
  have hn : |-A| < 1 := by simpa
  have ht := he (-A) (neg_nonneg.mpr ha) hn
  simp only [densityKernel_neg,norm_neg] at ht
  simp_rw [ht,←densityKernel_neg,densityKernel_integral hn,abs_of_nonpos ha]

lemma conv_bound (hA : |A| < 1) : ‖conv f y A‖ ≤ ‖f‖ := by
  refine (norm_integral_le_of_norm_le
    ((densityKernel_integrable hA).norm.mul_const ‖f‖) ?_).trans ?_
  · filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  rw [integral_mul_const,abs_integral hA]
  exact mul_le_of_le_one_left (norm_nonneg _) hA.le

lemma potential_deriv (hA : |A| < 1) :
    HasDerivAt (potential f y) (π^2*conv f y A) A := by
  obtain ⟨R,hR,h1⟩ := exists_between hA
  have h0 : R ∈ Ico (0:ℝ) 1 := ⟨(abs_nonneg A).trans hR.le,h1⟩
  let F (B x : ℝ) := logRemainder (π-π*B) x*f (x+y)
  let D (B x : ℝ) := π^2*densityKernel B x*f (x+y)
  let b (x : ℝ) := (π^2 * (densityBound R * R) * exp (-|x|))*‖f‖
  have hf (B) : Integrable (F B) := cost_integrable _ _ _
  have hm : AEStronglyMeasurable (D A) volume := by
    exact ((densityKernel_integrable hA).const_mul _).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hs : {B : ℝ | |B| < R} ∈ 𝓝 A := (isOpen_lt continuous_abs continuous_const).mem_nhds hR
  have hb : ∀ᵐ x : ℝ, ∀ B : ℝ, |B| < R → ‖D B x‖ ≤ b x := by
    refine Eventually.of_forall fun x B hB => ?_
    have hp := densityBound_pos h0
    have hu := (densityKernel_bound h0 hB.le x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB.le hp.le) (exp_pos _).le)
    unfold D b
    rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,mul_assoc (π^2) (densityBound R * R)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
      (f.norm_coe_le_norm _) (norm_nonneg _) (by have := h0.1;positivity)
  have hd : ∀ᵐ x : ℝ, ∀ B : ℝ, |B| < R → HasDerivAt (fun u => F u x) (D B x) B :=
    Eventually.of_forall fun x _ hB => (logRemainder_deriv (hB.trans h1) x).mul_const _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=b)
    hs (Eventually.of_forall fun B => (hf B).aestronglyMeasurable) (hf A) hm hb
    ((integrable_exp_neg_abs.const_mul _).mul_const _) hd).2
  have he : (∫ x, D A x) = π^2*conv f y A := by
    simp only [D,mul_assoc,integral_const_mul,conv]
  rw [he] at h
  exact h

end XXZ.Step70.Angular
end
