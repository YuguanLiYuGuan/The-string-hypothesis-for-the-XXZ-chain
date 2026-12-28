import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Step 61, equations (2) and (4). The row counts are inputs here.
We use choose (2k) (k+r) to extend each column by zeros beyond r = k. -/

open Finset
namespace XXZ.PhaseThreeCount

variable {n s : ℕ} {t : ℕ → ℕ}

/-- The triangular equations for the numbers of solutions of (1). -/
def Rows (n s : ℕ) (t : ℕ → ℕ) : Prop :=
  ∀ r ≤ n / s, ∑ k ∈ Icc r (n / s), (2*k).choose (k-r) * t k =
    (2*n).choose (n-r*s)

theorem choose_plus (k r : ℕ) (hr : r ≤ k) :
    (2*k).choose (k+r) = (2*k).choose (k-r) :=
  Nat.choose_symm_of_eq_add (by omega)

theorem extend_row (t : ℕ → ℕ) (K r : ℕ) :
    ∑ k ∈ Icc r K, (2*k).choose (k-r) * t k =
      ∑ k ∈ range (K+1), (2*k).choose (k+r) * t k := by
  calc
    _ = ∑ k ∈ Icc r K, (2*k).choose (k+r) * t k := by
      refine sum_congr rfl fun k hk => ?_
      rw [choose_plus k r (mem_Icc.mp hk).1]
    _ = _ := by
      refine sum_subset (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
        fun k hk h => ?_
      simp only [mem_range, mem_Icc] at hk h
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

/-- Multiply the rows of (2) by any weights and sum first over r. -/
theorem Rows.weighted {R : Type*} [CommSemiring R] (h : Rows n s t) (w : ℕ → R) :
    ∑ r ∈ range (n / s + 1), w r * ((2*n).choose (n-r*s) : R) =
      ∑ k ∈ range (n / s + 1), (t k : R) *
        ∑ r ∈ range (n / s + 1), w r * ((2*k).choose (k+r) : R) := by
  simp_rw [mul_sum]
  rw [sum_comm (f := fun k r => (t k : R) * (w r * ((2*k).choose (k+r) : R)))]
  refine sum_congr rfl fun r hr => ?_
  rw [← h r (Nat.le_of_lt_succ (mem_range.mp hr)), extend_row, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, mul_comm (t k : R), mul_assoc]

/-- Consecutive terms telescope, including the case r = k. -/
private theorem choose_diff (k r : ℕ) :
    2 * ((r : ℤ) * ((2*k).choose (k+r) : ℤ)) =
      ((2*k).choose (k+r) : ℤ) * ((k+r : ℕ) : ℤ) -
      ((2*k).choose (k+(r+1)) : ℤ) * ((k+(r+1) : ℕ) : ℤ) := by
  rw [← Nat.add_assoc, ← Nat.cast_mul ((2*k).choose (k+r+1)), Nat.choose_succ_right_eq]
  by_cases hr : r ≤ k
  · rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt (show 2*k < k+r by omega)]
    simp

/-- Step 61 §6, with zero terms added for r = 0 and k < r ≤ K. -/
theorem weighted_choose (k K : ℕ) (hk : k ≤ K) :
    2 * (∑ r ∈ range (K+1), (r : ℤ) * ((2*k).choose (k+r) : ℤ)) =
      (k : ℤ) * ((2*k).choose k : ℤ) := by
  rw [mul_sum]
  simp_rw [choose_diff]
  rw [sum_range_sub' (fun r => ((2*k).choose (k+r) : ℤ) * ((k+r : ℕ) : ℤ)),
    Nat.choose_eq_zero_of_lt (show 2*k < k+(K+1) by omega)]
  simp [mul_comm]

/-- The multiplicity-weighted sum of k over the half-filled branches. -/
theorem Rows.first_moment (h : Rows n s t) :
    ∑ k ∈ range (n / s + 1), (t k : ℤ) * ((2*k).choose k : ℤ) * k =
      2 * ∑ r ∈ range (n / s + 1), (r : ℤ) * ((2*n).choose (n-r*s) : ℤ) := by
  rw [h.weighted (fun r => (r : ℤ)), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_left_comm (2 : ℤ), weighted_choose k _ (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

/-- If each branch contributes order −(s−2)k, equation (2) gives (4).
No assumption on a specialization to homogeneous sites is made. -/
theorem Rows.order (h : Rows n s t) :
    ∑ k ∈ range (n / s + 1),
      (t k : ℤ) * ((2*k).choose k : ℤ) * (-((s : ℤ) - 2) * k) =
      -2 * ((s : ℤ) - 2) * ∑ r ∈ range (n / s + 1),
        (r : ℤ) * ((2*n).choose (n-r*s) : ℤ) := by
  rw [show (-2 : ℤ) * (s - 2 : ℤ) = -((s : ℤ)-2) * 2 by ring, mul_assoc,
    ← h.first_moment, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

end XXZ.PhaseThreeCount
