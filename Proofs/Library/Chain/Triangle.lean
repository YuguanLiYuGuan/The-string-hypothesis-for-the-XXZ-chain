import Mathlib

open MeasureTheory

namespace XXZ.AnnalsGibbs.Original

/-- Equality in the integral triangle inequality fixes the phase almost everywhere.
Keeping both norms as factors avoids dividing by a possibly zero integral. -/
theorem integral_phase {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hi : Integrable f μ) (h : ‖∫ a, f a ∂μ‖ = ∫ a, ‖f a‖ ∂μ) :
    ∀ᵐ a ∂μ, f a * (‖∫ b, f b ∂μ‖ : ℂ) = (∫ b, f b ∂μ) * (‖f a‖ : ℂ) := by
  set z := ∫ a, f a ∂μ
  have hle : (fun a ↦ inner ℝ z (f a)) ≤ᵐ[μ] (fun a ↦ ‖z‖ * ‖f a‖) :=
    .of_forall fun a ↦ real_inner_le_norm z (f a)
  have heq : (fun a ↦ inner ℝ z (f a)) =ᵐ[μ] (fun a ↦ ‖z‖ * ‖f a‖) := by
    refine (integral_eq_iff_of_ae_le (hi.const_inner z) (hi.norm.const_mul ‖z‖) hle).mp ?_
    rw [integral_inner hi, integral_const_mul, ← h]
    exact real_inner_self_eq_norm_mul_norm z
  filter_upwards [heq] with a ha
  rw [mul_comm (f a), mul_comm z, ← Complex.real_smul, ← Complex.real_smul]
  exact (inner_eq_norm_mul_iff_real.mp ha).symm

end XXZ.AnnalsGibbs.Original
