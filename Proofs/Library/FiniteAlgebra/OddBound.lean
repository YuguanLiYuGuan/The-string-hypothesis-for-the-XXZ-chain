import XXZ.PhaseThreeUpperCoefficients
import XXZ.Step37TransferPoly
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Step 65 §1. The filtration used on polynomials in
PhaseThreeUpperCoefficients, applied to unit denominators at w=0. -/
noncomputable section
open PowerSeries Finset
namespace XXZ.Step65.Series
abbrev R := Polynomial ℚ
abbrev S := PowerSeries R

def Bounded (F : S) := ∀ i : ℕ, (coeff i F).natDegree ≤ i

namespace Bounded
variable {F G : S}

theorem mul (a : Bounded F) (b : Bounded G) : Bounded (F*G) := by
  intro i
  rw [coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  exact (Polynomial.natDegree_mul_le ..).trans
    ((Nat.add_le_add (a x.1) (b x.2)).trans (mem_antidiagonal.mp hx).le)

theorem monomial {p : R} {n : ℕ} (a : p.natDegree ≤ n) :
    Bounded (C p * X^n) := by
  intro i
  rw [coeff_C_mul_X_pow]
  split
  · subst i; exact a
  · simp

theorem one : Bounded 1 := by
  simpa using monomial (p:=(1:R)) (n:=0) (by simp)

theorem pow (a : Bounded F) (n : ℕ) : Bounded (F^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ];exact ih.mul a

theorem add (a : Bounded F) (b : Bounded G) : Bounded (F+G) := by
  intro k
  rw [map_add]
  exact (Polynomial.natDegree_add_le ..).trans (max_le (a _) (b _))

theorem sub (a : Bounded F) (b : Bounded G) : Bounded (F-G) := by
  intro k
  rw [map_sub]
  exact (Polynomial.natDegree_sub_le ..).trans (max_le (a _) (b _))

theorem inv (a : Bounded F) : Bounded (invOfUnit F 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_invOfUnit]
    split
    · simp
    simp only [inv_one,Units.val_one,neg_mul,one_mul,Polynomial.natDegree_neg]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro x hx
    split
    · exact (Polynomial.natDegree_mul_le ..).trans
        ((Nat.add_le_add (a x.1) (ih x.2 (by assumption))).trans (mem_antidiagonal.mp hx).le)
    · simp

theorem subst (p : Polynomial R) (h : ∀ k, (p.coeff k).natDegree ≤ k)
    (a : Bounded F) : Bounded (∑ j ∈ range (p.natDegree+1), C (p.coeff j) * (X*F)^j) := by
  intro k
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  rw [mul_pow,←mul_assoc]
  exact ((monomial (h j)).mul (a.pow j)) k

end Bounded
end XXZ.Step65.Series
