import XXZ.PhaseThreeCountInverse
import XXZ.PhaseThreeCountThreeRec

/-! Step 61 §6, the free point s = 2. Here the recurrence comes
from (2+x+x⁻¹−2)^2 = 2+x²+x⁻². -/

open Finset
namespace XXZ.PhaseThreeCount
namespace Two

open Three (V V_step)

private theorem V_two (n : ℕ) (r : ℤ) :
    V (n+2) (2*r) - 4*V (n+1) (2*r) + 4*V n (2*r) =
      V n (2*(r-1)) + 2*V n (2*r) + V n (2*(r+1)) := by
  simp only [show n+2 = n+1+1 by omega, V_step]
  ring_nf

def count (n k : ℕ) : ℕ := n.choose (2*k) * 2^(n-2*k)

private theorem scale (n k a : ℕ) (ha : a ≤ 2) (hk : 2*k ≤ n) :
    (2 : ℤ)^(2-a) * count (n+a) (k+1) =
      (2 : ℤ)^(n-2*k) * ((n+a).choose (2*k+2) : ℤ) := by
  unfold count
  rw [show 2*(k+1) = 2*k+2 by omega, mul_comm ((n+a).choose (2*k+2))]
  by_cases h : n+a < 2*k+2
  · simp [Nat.choose_eq_zero_of_lt h]
  · push_cast
    rw [← mul_assoc, ← pow_add, show 2-a+(n+a-(2*k+2)) = n-2*k by omega]

private theorem step (n k : ℕ) :
    (count (n+2) (k+1) : ℤ) - 4*count (n+1) (k+1) + 4*count n (k+1) = count n k := by
  by_cases h : 2*k ≤ n
  · have h0 := scale n k 0 (by omega) h
    have h1 := scale n k 1 (by omega) h
    have h2 := scale n k 2 (by omega) h
    norm_num at h0 h1 h2
    rw [Nat.choose_succ_succ' (n+1) (2*k+1), Nat.choose_succ_succ',
      Nat.choose_succ_succ'] at h2
    rw [Nat.choose_succ_succ' n (2*k+1)] at h1
    conv_rhs => unfold count
    push_cast at *
    linear_combination h2 - 2*h1 + h0
  · simp [count, Nat.choose_eq_zero_of_lt (show n+2 < 2*(k+1) by omega),
      Nat.choose_eq_zero_of_lt (show n+1 < 2*(k+1) by omega),
      Nat.choose_eq_zero_of_lt (show n < 2*(k+1) by omega), Nat.choose_eq_zero_of_lt (show n < 2*k by omega)]

private def S (n : ℕ) (r : ℤ) : ℤ :=
  ∑ k ∈ range (n / 2 + 1), V k r * count n k

private theorem extend (n K : ℕ) (r : ℤ) (hk : n / 2 ≤ K) :
    S n r = ∑ k ∈ range (K+1), V k r * count n k := by
  refine sum_subset (range_mono (by omega)) fun k _ h => ?_
  rw [mem_range] at h
  simp [count, Nat.choose_eq_zero_of_lt (show n < 2*k by omega)]

private theorem S_step (n : ℕ) (r : ℤ) :
    S (n+2) r - 4*S (n+1) r + 4*S n r = S n (r-1) + 2*S n r + S n (r+1) := by
  conv_lhs => rw [extend (n+2) (n/2+1) r (by omega), extend (n+1) (n/2+1) r (by omega),
    extend n (n/2+1) r (by omega)]
  unfold S
  simp_rw [mul_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    sum_range_succ']
  have h : V 0 r * (count (n+2) 0 : ℤ) - 4*(V 0 r * count (n+1) 0) +
      4*(V 0 r * count n 0) = 0 := by
    simp [count, pow_add]
    ring
  rw [h, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [V_step]
  linear_combination (V k (r-1) + 2 * V k r + V k (r+1)) * step n k

private theorem S_eq (n : ℕ) (r : ℤ) : S n r = V n (2*r) := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    match n with
    | 0 =>
      by_cases h : r = 0
      · subst r
        norm_num [S, count, V, Nat.choose]
      · norm_num [S, count, Nat.choose]
        unfold V
        rw [Nat.choose_eq_zero_of_lt (show 2*0 < 0+r.natAbs by omega),
          Nat.choose_eq_zero_of_lt (by omega)]
    | 1 =>
      by_cases h : r = 0
      · subst r
        norm_num [S, count, V, Nat.choose]
      · norm_num [S, count, Nat.choose]
        unfold V
        rw [Nat.choose_eq_zero_of_lt (show 2*0 < 0+r.natAbs by omega),
          Nat.choose_eq_zero_of_lt (by omega)]
        norm_num
    | n+2 =>
      linear_combination S_step n r + 4 * ih (n+1) (by omega) r - 4 * ih n (by omega) r +
        ih n (by omega) (r-1) + 2 * ih n (by omega) r + ih n (by omega) (r+1) - V_two n r

theorem rows (n : ℕ) : Rows n 2 (count n) := by
  intro r hr
  rw [extend_row, ← choose_plus _ _ ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hr)]
  have h := S_eq n (r : ℤ)
  unfold S V at h
  rw [Int.natAbs_mul, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 by decide,
    Nat.mul_comm 2 r] at h
  exact_mod_cast h

end Two

theorem Rows.two {n : ℕ} {t : ℕ → ℕ} (h : Rows n 2 t) (k : ℕ) (hk : k ≤ n/2) :
    t k = n.choose (2*k) * 2^(n-2*k) :=
  h.unique (Two.rows n) k hk

end XXZ.PhaseThreeCount
