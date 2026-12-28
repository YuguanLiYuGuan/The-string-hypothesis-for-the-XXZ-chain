import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Alternative to matrix spectral factorization in step 65, station §2.
On the Hilbert space of equivariant boundary sections let J represent
the reflected pairing. Operators symmetric for this form are bounded
in the positive metric |J| with no loss. We use the operator monotonicity
of the square root from Mathlib. -/
noncomputable section
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder
namespace XXZ.Step65.Hardy
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
variable {J M S : H →L[ℂ] H}


theorem cross (M A : Op) :
    star A * (M * star M) * A ≤ ‖M‖^2 • (star A * A) := by
  simpa only [Algebra.algebraMap_eq_smul_one,mul_smul_comm,smul_mul_assoc,mul_one] using
    star_left_conjugate_le_conjugate (CStarAlgebra.mul_star_le_algebraMap_norm_sq M) A

set_option maxHeartbeats 600000 in
theorem ineq_self (hJ : IsSelfAdjoint J) (hM : J * M = star M * J)
    (hS : 0 ≤ S) (hs : S * S = J * J) : star M * S * M ≤ ‖M‖^2 • S := by
  have hh : star M * (S * S)*M ≤ ‖M‖^2 • (S * S) := by
    have hM' : star M * J = J * M := hM.symm
    rw [hs,← mul_assoc,hM',mul_assoc J M J,mul_assoc J, mul_assoc M, hM]
    simpa only [hJ.star_eq,mul_assoc] using cross M J
  have hy := star_left_conjugate_nonneg hS M
  have hk : 0 ≤ ‖M‖^2 • S := smul_nonneg (by positivity) hS
  have hi := cross M (S * M)
  rw [star_mul,hS.star_eq] at hi
  have h : (star M * S * M)*(star M * S * M) ≤ (‖M‖^2 • S)*(‖M‖^2 • S) := by
    simp only [mul_assoc] at hh hi
    rw [smul_mul_assoc,mul_smul_comm]
    simp only [mul_assoc]
    exact hi.trans (smul_le_smul_of_nonneg_left hh (sq_nonneg _))
  simpa only [CFC.sqrt_mul_self _ hy,CFC.sqrt_mul_self _ hk] using CFC.sqrt_le_sqrt _ _ h

omit [CompleteSpace H] in
theorem square_unit (hu : IsUnit J)
    (h : S*S=J*J) : IsUnit S := by
  rw [←isUnit_pow_iff (by decide : (2:ℕ) ≠ 0),sq,h]
  exact hu.mul hu

theorem sqrt_unit (hs : 0 ≤ S) (hu : IsUnit S) : IsUnit (CFC.sqrt S) := by
  rw [←isUnit_pow_iff (by decide : (2:ℕ) ≠ 0),sq,CFC.sqrt_mul_sqrt_self _ hs]
  exact hu

omit [CompleteSpace H] in
theorem unit_bijective (hu : IsUnit S) : Function.Bijective S := by
  obtain ⟨u,rfl⟩ := hu
  have l : Function.LeftInverse ((↑u⁻¹ : Op) : H → H) ((↑u : Op) : H → H) := by
    intro x
    change ((↑u⁻¹ : Op)*↑u) x = x
    rw [Units.inv_mul]
    rfl
  have r : Function.RightInverse ((↑u⁻¹ : Op) : H → H) ((↑u : Op) : H → H) := by
    intro x
    change ((↑u : Op)*↑u⁻¹) x = x
    rw [Units.mul_inv]
    rfl
  exact ⟨l.injective,r.surjective⟩

theorem metric (hJ : IsSelfAdjoint J) (hM : J*M = star M*J)
    (hS : 0 ≤ S) (hs : S*S=J*J) (x : H) :
    ‖CFC.sqrt S (M x)‖ ≤ ‖M‖ * ‖CFC.sqrt S x‖ := by
  let T := CFC.sqrt S
  have hT : star T = T := (CFC.sqrt_nonneg S).star_eq
  have htt : T*T=S := CFC.sqrt_mul_sqrt_self _ hS
  have h : star (T*M)*(T*M) ≤ star (‖M‖ • T)*(‖M‖ • T) := by
    rw [star_mul,star_smul,star_trivial ‖M‖,hT,smul_mul_assoc,mul_smul_comm,htt,smul_smul,
      mul_assoc,← mul_assoc T,htt,← mul_assoc,← sq]
    exact ineq_self hJ hM hS hs
  have hv := (ContinuousLinearMap.norm_map_le_norm_map_iff_le (T*M) (‖M‖ • T)).mpr h x
  rw [smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at hv
  exact hv

end XXZ.Step65.Hardy
end
