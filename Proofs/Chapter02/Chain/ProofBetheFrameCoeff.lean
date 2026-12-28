import ProofBetheFrameDefs

/-! The actual Bethe roots give coefficient vectors in the scaled
Q basis. No re-selection in the space of solutions is made. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
set_option maxHeartbeats 550000

variable {L M : ℕ} {z : ℂ} {J : Type} [Fintype J]

private theorem scale_coeff {x : ℂ} (hx : x ≠ 0) {q : Fin (M+1) → ℂ} (hq : q ≠ 0) :
    (fun j : Fin (M+1) => x^j.val * q j) ≠ 0 := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp hq
  intro he
  exact mul_ne_zero (pow_ne_zero j.val hx) h (congrFun he j)

theorem per_coeff (hz : z ≠ 0) (hM : Fintype.card J = M) (v : J → ℂ)
    (θ : Fin L → ℂ) (η w : ℂ) (τ : ℂ → ℂ) :
    ∃ q : Fin (M+1) → ℂ, q ≠ 0 ∧ ∀ u,
      (perEq M z θ η w τ).eval q (2*u+η) = ∏ i, sinh (z*u - v i) := by
  obtain ⟨q,hq,he⟩ := factor_product hM (fun i => v i + z*η/2)
  refine ⟨_,scale_coeff hz hq,fun u => ?_⟩
  have h := he (z*(2*u+η))
  have hm (i) : z*(2*u+η)/2 - (v i + z*η/2) = z*u - v i := by ring
  simp only [hm] at h
  rw [← h]
  unfold Q.Equation.eval dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [perEq,Limit.s_ne hz,Limit.c,← mul_div_assoc,mul_pow,inv_pow]
  have hx := pow_ne_zero j.val hz
  field_simp

theorem op_coeff (hz : z ≠ 0) (hM : Fintype.card J = M) (v : J → ℂ)
    (θ : Fin L → ℂ) (η p q : ℂ) (τ : ℂ → ℂ) :
    ∃ c : Fin (M+1) → ℂ, c ≠ 0 ∧ ∀ u,
      (opEq M z θ η p q τ).eval c (2*u+η) = Open.poly (z*η) v Finset.univ (z*u) := by
  obtain ⟨c,hc,he⟩ := Open.equation_product hM v (z*η) (z • θ) (p*z⁻¹) (q*z⁻¹)
  have hn : c ≠ 0 := by
    intro h
    exact one_ne_zero (hc.symm.trans (congrFun h (Fin.last M)))
  refine ⟨_,scale_coeff (pow_ne_zero 2 hz) hn,fun u => ?_⟩
  rw [← he]
  unfold Q.Equation.eval dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [opEq,Open.equation,Limit.s_ne hz,← mul_div_assoc,mul_pow,inv_pow,
    mul_add,mul_left_comm z 2]
  have hx := pow_ne_zero j.val hz
  field_simp

#print axioms per_coeff
#print axioms op_coeff
end XXZ.Annals55.BetheFrame
