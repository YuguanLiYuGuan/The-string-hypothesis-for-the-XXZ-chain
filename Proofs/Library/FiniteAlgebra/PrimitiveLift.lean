import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp

/-! Step 60, values §1. Clear the denominator in q^m P(q + q⁻¹).
The first nonzero coefficient is the leading coefficient of P, even after
reduction to a field of positive characteristic when the degree drops. -/

noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed.Comparison

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

def lift (m : ℕ) (P : R[X]) : R[X] :=
  ∑ j ∈ range (m+1), X^(m-j) * ((1+X^2)^j * C (P.coeff j))

theorem map_lift (f : R →+* S) (m : ℕ) (P : R[X]) :
    (lift m P).map f = lift m (P.map f) := by
  simp [lift, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add]

theorem lift_coeff {P : R[X]} (h : P.natDegree ≤ m) :
    (lift m P).coeff (m-P.natDegree) = P.leadingCoeff := by
  rw [lift, finsetSum_coeff, sum_eq_single P.natDegree]
  · simp [coeff_X_pow_mul', coeff_zero_eq_eval_zero]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hl|hl
    · rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    · simp [coeff_eq_zero_of_natDegree_lt hl]
  · simp [Nat.lt_succ_of_le h]

theorem lift_ne_zero {P : R[X]} (h : P.natDegree ≤ m) (hP : P ≠ 0) :
    lift m P ≠ 0 := by
  intro he
  apply leadingCoeff_ne_zero.mpr hP
  rw [← lift_coeff h, he, coeff_zero]

theorem trailingCoeff_lift {P : R[X]} (h : P.natDegree ≤ m) :
    (lift m P).trailingCoeff = P.leadingCoeff := by
  by_cases hP : P = 0
  · simp [hP, lift]
  have hn : (lift m P).coeff (m-P.natDegree) ≠ 0 :=
    (lift_coeff h).symm ▸ leadingCoeff_ne_zero.mpr hP
  have ht : (lift m P).natTrailingDegree = m-P.natDegree := by
    apply le_antisymm (natTrailingDegree_le_of_ne_zero hn)
    by_contra! hl
    apply trailingCoeff_ne_zero.mpr (lift_ne_zero h hP)
    unfold trailingCoeff
    generalize (lift m P).natTrailingDegree = k at *
    rw [lift, finsetSum_coeff]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ≤ P.natDegree
    · rw [coeff_X_pow_mul', ite_eq_right (by omega)]
    · simp [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
  rw [trailingCoeff, ht, lift_coeff h]

theorem trailingCoeff_map (f : R →+* S) (hf : Function.Injective f) (P : R[X]) :
    (P.map f).trailingCoeff = f P.trailingCoeff := by
  by_cases hp : P = 0
  · simp [hp]
  have h : (P.map f).natTrailingDegree = P.natTrailingDegree := by
    rw [natTrailingDegree_eq_support_min' ((Polynomial.map_ne_zero_iff hf).mpr hp),
      natTrailingDegree_eq_support_min' hp]
    simp [support_map_of_injective P hf]
  rw [trailingCoeff, h, coeff_map]
  rfl

theorem eval_lift {P : ℚ[X]} (h : P.natDegree ≤ m) {q : ℚ} (hq : q ≠ 0) :
    (lift m P).eval q = q^m * P.eval (q+q⁻¹) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), Finset.mul_sum, lift, eval_finsetSum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : 1+q^2 = q*(q+q⁻¹) := by field_simp; ring
  simp only [eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_C, he, mul_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hj', pow_add]
  ring

end XXZ.Step61.Fixed.Comparison
