import XXZ.FcBoxCountLimit
import XXZ.FcWeightTopCoeff
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Degree comparison for (F). Both rank inequalities below require
a comparison of the filtered dimensions with an additive offset. -/

open Finset
namespace XXZ.Step37.FcWronskian
open WeightedMap

private theorem descending_product (n : ℕ) :
    ∏ i : Fin n, (n-i.val) = n.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun i => n-i), Nat.factorial_eq_prod_range_add_one,
    ← prod_range_reflect (fun i => i+1)]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  omega

theorem inputWeight_prod (n : ℕ) :
    ∏ i : Index n, inputWeight i = n.factorial^2 := by
  rw [Fintype.prod_sum_type]
  change (∏ i : Fin n, (n-i.val)) * (∏ i : Fin n, (n-i.val)) = _
  rw [descending_product, sq]

theorem outputWeight_prod (n : ℕ) :
    ∏ i : Index n, outputWeight i = (n+n).factorial := by
  exact (Equiv.prod_comp finSumFinEquiv (fun i : Fin (n+n) => n+n-i.val)).trans
    (descending_product (n+n))

theorem inputWeight_pos {n : ℕ} (i : Index n) : 0 < inputWeight i :=
  Nat.sub_pos_of_lt (Sum.elim id id i).isLt

theorem outputWeight_pos {n : ℕ} (i : Index n) : 0 < outputWeight i :=
  Nat.sub_pos_of_lt (finSumFinEquiv i).isLt

private theorem degree_ratio (n : ℕ) :
    (n+n).factorial = (2*n).choose n * n.factorial^2 := by
  rw [two_mul, sq, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]

/-- The input dimension bounded by r copies of the output dimension
gives the lower bound on r. -/
theorem box_le_rank (n r c : ℕ)
    (h : ∀ m, boxCount (@inputWeight n) m ≤ r * boxCount (@outputWeight n) (m+c)) :
    (2*n).choose n ≤ r := by
  have hh := box_compare inputWeight outputWeight inputWeight_pos outputWeight_pos
    1 r c (fun m => (one_mul _).le.trans (h m))
  rw [one_mul, outputWeight_prod, inputWeight_prod, degree_ratio] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos (Nat.factorial_pos _) _)

/-- The reverse comparison gives the upper bound on r. -/
theorem box_rank_le (n r c : ℕ)
    (h : ∀ m, r * boxCount (@outputWeight n) m ≤ boxCount (@inputWeight n) (m+c)) :
    r ≤ (2*n).choose n := by
  have hh := box_compare outputWeight inputWeight outputWeight_pos inputWeight_pos
    r 1 c (fun m => (h m).trans (one_mul _).symm.le)
  rw [one_mul, outputWeight_prod, inputWeight_prod, degree_ratio] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos (Nat.factorial_pos _) _)

end XXZ.Step37.FcWronskian
