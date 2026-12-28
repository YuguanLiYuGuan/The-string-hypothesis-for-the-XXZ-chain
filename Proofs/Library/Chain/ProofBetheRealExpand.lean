import ProofBetheFrameDefs

/-! Every coefficient vector has a polynomial of degree at most M in
the variable used for the degree-drop argument, including coefficients
whose endpoint coordinates vanish. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex WithLp
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped ComplexConjugate ComplexOrder
set_option maxHeartbeats 750000

variable {L M : ℕ} {l : List (Fin L)} {z η : ℂ} {θ : Fin L → ℂ} {t b d : ℝ} {per : Bool}
  {B : Frame L M} {τ : Values L M} {c : Coeff L M}

open Polynomial Separate

private def Pm (z η : ℂ) : ℂ[X] :=
  C (z⁻¹ / 2) * (C (exp (z*η/2))*X - C (exp (-(z*η/2))))

private def Pp (z η : ℂ) : ℂ[X] :=
  C (1 / 2) * (C (exp (z*η/2))*X + C (exp (-(z*η/2))))

private theorem linear (a b c : ℂ) :
    (C a * (C b * X + C c)).natDegree ≤ 1 ∧ (C a * (C b * X - C c)).natDegree ≤ 1 := by
  have h : (C b * X).natDegree ≤ 1 := (natDegree_C_mul_le ..).trans natDegree_X.le
  exact ⟨(natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans
    (max_le h (by simp))), (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans
    (max_le h (by simp)))⟩

private theorem shifted_s (hz : z ≠ 0) (η u : ℂ) :
    Limit.s z ((2*u+η)/2) = exp (-(z*u)) * (Pm z η).eval (perY (z*u)) := by
  simp only [Limit.s_ne hz,Pm,eval_mul,eval_sub,eval_C,eval_X,perY,sinh,
    show z*((2*u+η)/2) = z*u + z*η/2 by ring,neg_add,exp_add]
  rw [exp_neg (z*u)]
  have h := exp_ne_zero (z*u)
  field_simp

private theorem shifted_c (z η u : ℂ) :
    Limit.c z ((2*u+η)/2) = exp (-(z*u)) * (Pp z η).eval (perY (z*u)) := by
  simp only [Limit.c,Pp,eval_mul,eval_add,eval_C,eval_X,perY,cosh,
    show z*((2*u+η)/2) = z*u + z*η/2 by ring,neg_add,exp_add]
  rw [exp_neg (z*u)]
  have h := exp_ne_zero (z*u)
  field_simp

theorem periodic_expand (hz : z ≠ 0) (M : ℕ) (θ : Fin L → ℂ)
    (η w : ℂ) (f : ℂ → ℂ) (r : Fin (M+1) → ℂ) :
    ∃ R : ℂ[X], R.natDegree ≤ M ∧ ∀ u,
      (perEq M z θ η w f).eval r (2*u+η) = wave M perY R (z*u) := by
  refine ⟨∑ j : Fin (M+1), C (r j) * ((Pm z η)^j.val * (Pp z η)^(M-j.val)),?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j _
    have hm : (Pm z η).natDegree ≤ 1 := (linear _ _ _).2
    have hp : (Pp z η).natDegree ≤ 1 := (linear _ _ _).1
    refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_pow,natDegree_pow]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ hp)).trans
      (by simp [Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)])
  intro u
  rw [wave,eval_finsetSum,Finset.mul_sum]
  unfold Q.Equation.eval dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [perEq,shifted_s hz,shifted_c,eval_mul,eval_C,eval_pow,mul_pow]
  have he (x : ℂ) : x^M = x^j.val * x^(M-j.val) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
  rw [he]
  ring

theorem open_expand (hz : z ≠ 0) (M : ℕ) (θ : Fin L → ℂ)
    (η p q : ℂ) (f : ℂ → ℂ) (r : Fin (M+1) → ℂ) :
    ∃ R : ℂ[X], R.natDegree ≤ M ∧ ∀ u,
      (opEq M z θ η p q f).eval r (2*u+η) = wave 0 (opY (z*η)) R (z*u) := by
  refine ⟨∑ j : Fin (M+1), C (((z⁻¹)^2)^j.val * r j) * X^j.val,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le ..).trans (by simpa using Nat.le_of_lt_succ j.isLt)
  intro u
  rw [wave,pow_zero,one_mul,eval_finsetSum]
  unfold Q.Equation.eval dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [opEq,Limit.s_ne hz,eval_mul,eval_C,eval_X,eval_pow,opY,
    show z*((2*u+η)/2) = z*u + z*η/2 by ring,mul_pow]
  ring

#print axioms periodic_expand
#print axioms open_expand
end XXZ.Annals55.BetheFrame
