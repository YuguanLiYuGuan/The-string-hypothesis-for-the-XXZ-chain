import XXZ.PhaseThreeCountInverse
import XXZ.PhaseThreeCountThreeSum

/-! Step 61 §7, equation (17). The candidate counts are the first
differences of D(n,k). We first check all the equations, including
those for r > 0, then use uniqueness and simplify the difference. -/

open Finset
namespace XXZ.PhaseThreeCount
namespace Three

/-- The closed form without division. Only n > 0 is used. -/
def count (n k : ℕ) := D n k - D (n-1) k

theorem rows (n : ℕ) (hn : 0 < n) : Rows n 3 (count n) := by
  obtain _ | n := n
  · omega
  intro r hr
  rw [extend_row, ← choose_plus _ _ ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp hr)]
  have h := S_diff n (r : ℤ)
  rw [S_extend n ((n+1)/3) _ (by omega)] at h
  unfold S at h
  rw [← sum_sub_distrib] at h
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum]
  unfold V at h
  rw [Int.natAbs_mul, Int.natAbs_natCast, show (3 : ℤ).natAbs = 3 by decide,
    Nat.mul_comm 3 r] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun k _ => ?_
  rw [count, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sub (D_mono n k),
    mul_sub]

private theorem prev (n k : ℕ) (hn : 0 < n) (hk : k ≤ n/3) :
    3*(n-k)*D (n-1) k = (n-3*k)*D n k := by
  by_cases he : n = 3*k
  · rw [D_zero (n-1) k (by omega), show n-3*k = 0 by omega, zero_mul, mul_zero]
  have hc := Nat.choose_mul_succ_eq (n-1-k) (2*k)
  rw [show n-1-k+1 = n-k by omega, show n-k-2*k = n-3*k by omega] at hc
  unfold D
  calc
    _ = 3^(n-1-3*k) * 3 * ((n-1-k).choose (2*k) * (n-k)) := by ring
    _ = _ := by
      rw [hc, ← pow_succ, show n-1-3*k+1 = n-3*k by omega]
      ring

theorem count_eq (n k : ℕ) (hn : 0 < n) (hk : k ≤ n/3) :
    3*(n-k)*count n k = 2*n*D n k := by
  rw [count, Nat.mul_sub, prev n k hn hk]
  apply Nat.sub_eq_of_eq_add
  rw [← add_mul, show 2*n + (n-3*k) = 3*(n-k) by omega]

end Three

variable {n : ℕ} {t : ℕ → ℕ}

/-- Equation (17), with the denominator cleared over ℕ. -/
theorem Rows.three_nat (h : Rows n 3 t) (hn : 0 < n) (k : ℕ) (hk : k ≤ n/3) :
    3*(n-k)*t k = 2*n* (n-k).choose (2*k) * 3^(n-3*k) := by
  rw [h.unique (Three.rows n hn) k hk, Three.count_eq n k hn hk, Three.D]
  ring

/-- Equation (17) for every solution of the triangular system at s = 3.
The range 0 ≤ k ≤ ⌊n/3⌋ and n > 0 ensure n−k > 0. -/
theorem Rows.three (h : Rows n 3 t) (hn : 0 < n) (k : ℕ) (hk : k ≤ n/3) :
    (t k : ℚ) = 2*n / (3*((n : ℚ)-k)) *
      ((n-k).choose (2*k) : ℚ) * 3^(n-3*k) := by
  have hnk : (k : ℚ) < n := by exact_mod_cast (show k < n by omega)
  have hd : (3 : ℚ) * (n-k : ℚ) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hnk.ne')
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hd, mul_comm (t k : ℚ),
    ← Nat.cast_sub (by omega : k ≤ n)]
  exact_mod_cast h.three_nat hn k hk

end XXZ.PhaseThreeCount
