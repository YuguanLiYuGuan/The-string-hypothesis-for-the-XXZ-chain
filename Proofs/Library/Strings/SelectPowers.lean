import StringsIX.SelectFixed

/-! Exponential coordinates for a periodic Baxter polynomial. We keep
the factors of 2 in the coefficients of P so that the prefactor is
exactly exp(-Mw/2) before taking any logarithms. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Polynomial
variable {M : ℕ}

def cylinder (q : Fin (M+1) → ℂ) : ℂ[X] :=
  ∑ j, ((X - C 1) * C (1/2)) ^ j.val * ((X + C 1) * C (1/2)) ^ (M-j.val) * C (q j)

def homogeneous (q : Fin (M+1) → ℂ) (w : ℂ) :=
  ∑ j, sinh (w/2) ^ j.val * cosh (w/2) ^ (M-j.val) * q j

theorem cylinder_degree (q : Fin (M+1) → ℂ) : (cylinder q).natDegree ≤ M := by
  unfold cylinder
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  apply natDegree_mul_le.trans
  have h₁ : ((X - C (1:ℂ)) * C (1/2)).natDegree ≤ 1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C,natDegree_C,add_zero]
  have h₂ : ((X + C (1:ℂ)) * C (1/2)).natDegree ≤ 1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_add_C,natDegree_C,add_zero]
  have ha {p : ℂ[X]} (h : p.natDegree ≤ 1) (n : ℕ) : (p^n).natDegree ≤ n :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n h).trans_eq (mul_one n))
  exact (Nat.add_le_add (ha h₁ _) (ha h₂ _)).trans_eq
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

theorem exp_pair (w : ℂ) :
    (exp w - 1) * (1/2) = exp (w/2) * sinh (w/2) ∧
    (exp w + 1) * (1/2) = exp (w/2) * cosh (w/2) := by
  have ha : exp (w/2) * exp (w/2) = exp w := by rw [← exp_add,add_halves]
  have hb : exp (w/2) * exp (-(w/2)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  rw [sinh,cosh]
  constructor
  · linear_combination (hb-ha)/2
  · linear_combination -(ha+hb)/2

theorem cylinder_eval (q : Fin (M+1) → ℂ) (w : ℂ) :
    (cylinder q).eval (exp w) = exp (w/2)^M * homogeneous q w := by
  rw [cylinder,eval_finsetSum,homogeneous,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_mul,eval_pow,eval_add,eval_sub,eval_C,eval_X]
  rw [(exp_pair w).1,(exp_pair w).2,mul_pow,mul_pow]
  have h : exp (w/2)^M = exp (w/2)^j.val * exp (w/2)^(M-j.val) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
  rw [h]
  ring

theorem cylinder_ne {q : Fin (M+1) → ℂ} (h : homogeneous q ≠ 0) : cylinder q ≠ 0 := by
  intro he
  apply h
  funext w
  have hw := cylinder_eval q w
  rw [he,eval_zero] at hw
  exact (mul_eq_zero.mp hw.symm).resolve_left (pow_ne_zero _ (exp_ne_zero _))

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.cylinder_degree
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.exp_pair
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.cylinder_eval
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.cylinder_ne
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
