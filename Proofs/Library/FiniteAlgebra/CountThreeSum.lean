import XXZ.PhaseThreeCountThreeRec

/-! Sum the coefficients D(n,k) against each column of (2). The two
recurrences have the same right-hand side after shifting the index k
by one and using Pascal's rule. Taking the difference in n then yields
the required rows for all positive n. -/

open Finset
namespace XXZ.PhaseThreeCount.Three

def S (n : ℕ) (r : ℤ) : ℤ :=
  ∑ k ∈ range (n / 3 + 1), V k r * D n k

theorem S_extend (n K : ℕ) (r : ℤ) (hk : n / 3 ≤ K) :
    S n r = ∑ k ∈ range (K+1), V k r * D n k := by
  refine sum_subset (range_mono (by omega)) fun k _ h => ?_
  rw [mem_range] at h
  rw [D_zero n k (by omega), Nat.cast_zero, mul_zero]

theorem S_step (n : ℕ) (r : ℤ) :
    S (n+3) r - 6*S (n+2) r + 9*S (n+1) r =
      S n (r-1) + 2*S n r + S n (r+1) := by
  rw [S_extend (n+3) (n/3+1) r (by omega), S_extend (n+2) (n/3+1) r (by omega),
    S_extend (n+1) (n/3+1) r (by omega)]
  unfold S
  simp_rw [mul_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    sum_range_succ']
  apply add_eq_of_eq_sub
  rw [show V 0 r * (D (n+3) 0 : ℤ) - 6 * (V 0 r * D (n+2) 0) +
      9 * (V 0 r * D (n+1) 0) = 0 by linear_combination V 0 r * D_const n, sub_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [V_step]
  linear_combination (V k (r-1) + 2 * V k r + V k (r+1)) * D_step n k

private theorem initial (r : ℤ) :
    (S 1 r - S 0 r = V 1 (3*r)) ∧ (S 2 r - S 1 r = V 2 (3*r)) ∧
    (S 3 r - S 2 r = V 3 (3*r)) := by
  norm_num [S, D, sum_range_succ, Nat.choose]
  by_cases h0 : r = 0
  · subst r
    norm_num [V, Nat.choose]
  · unfold V
    have e : (3*r).natAbs = 3*r.natAbs := by omega
    rw [e, Nat.choose_eq_zero_of_lt (show 2*0 < 0+r.natAbs by omega),
      Nat.choose_eq_zero_of_lt (show 2*1 < 1+3*r.natAbs by omega),
      Nat.choose_eq_zero_of_lt (show 2*2 < 2+3*r.natAbs by omega)]
    by_cases h1 : r.natAbs = 1
    · rw [h1]
      norm_num [Nat.choose]
    · rw [Nat.choose_eq_zero_of_lt (show 2*1 < 1+r.natAbs by omega),
        Nat.choose_eq_zero_of_lt (show 2*3 < 3+3*r.natAbs by omega)]
      norm_num

/-- The first difference supplies the numerator 1−v of the generating
function (1−v)(1−3v)/((1−3v)^2−uv^3). -/
theorem S_diff (n : ℕ) (r : ℤ) :
    S (n+1) r - S n r = V (n+1) (3*r) := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    match n with
    | 0 => exact (initial r).1
    | 1 => exact (initial r).2.1
    | 2 => exact (initial r).2.2
    | n+3 =>
      linear_combination S_step (n+1) r - S_step n r +
        6 * ih (n+2) (by omega) r - 9 * ih (n+1) (by omega) r +
        ih n (by omega) (r-1) + 2 * ih n (by omega) r + ih n (by omega) (r+1) -
        V_three (n+1) r

end XXZ.PhaseThreeCount.Three
