import XXZ.PhaseThreeCount
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Step 61, count §7. On each block of length s compare j times its
binomial coefficient with the two endpoint values. Summing the endpoints
on the grid gives the same sum on either side, since the first and last
terms vanish. This avoids locating the maximum of the weighted sequence. -/

noncomputable section
open Finset
namespace XXZ.PhaseThreeCount

namespace Grid

def C (n j : ℕ) : ℝ := (2*n).choose (n+j)
def A (n j : ℕ) : ℝ := j * C n j

theorem nonneg (n j : ℕ) : 0 ≤ C n j := Nat.cast_nonneg _

theorem decreasing (n : ℕ) : Antitone (C n) := by
  apply antitone_nat_of_succ_le
  intro j
  unfold C
  apply Nat.cast_le.mpr
  by_cases hj : j+1 ≤ n
  · rw [choose_plus n _ hj, choose_plus n j (by omega)]
    conv_rhs => rw [show n-j=n-(j+1)+1 by omega]
    exact Nat.choose_le_succ_of_lt_half_left (by omega)
  · rw [Nat.choose_eq_zero_of_lt (show 2*n < n+(j+1) by omega)]
    exact Nat.zero_le _

theorem block_sum (f : ℕ → ℝ) (s K : ℕ) :
    ∑ j ∈ range (K*s), f j =
      ∑ r ∈ range K, ∑ i ∈ range s, f (r*s+i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem right (n s K : ℕ) :
    ∑ j ∈ range (K*s), A n j ≤
      (s : ℝ) * (∑ r ∈ range K, A n (r*s)) + s * ∑ j ∈ range (K*s), C n j := by
  rw [block_sum,block_sum (C n),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [mul_sum,show (s : ℝ) * A n (r*s) = ∑ _i ∈ range s, A n (r*s) by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold A
  rw [Nat.cast_add,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (decreasing n (Nat.le_add_right _ _))
      (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) (nonneg _ _))

theorem left (n s K : ℕ) (hk : n < K*s) :
    (s : ℝ) * (∑ r ∈ range K, A n (r*s)) ≤
      ∑ j ∈ range (K*s), A n j + s * ∑ j ∈ range (K*s), C n j := by
  have shift : ∑ r ∈ range K, A n (r*s) = ∑ r ∈ range K, A n ((r+1)*s) := by
    have h := sum_range_succ' (fun r => A n (r*s)) K
    rw [sum_range_succ] at h
    have hk0 : A n (K*s) = 0 := by
      simp [A,C,Nat.choose_eq_zero_of_lt (show 2*n < n+K*s by omega)]
    simpa only [hk0,zero_mul,show A n 0 = 0 by simp [A],add_zero] using h
  rw [shift,block_sum,block_sum (C n),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [mul_sum,show (s : ℝ) * A n ((r+1)*s) = ∑ _i ∈ range s, A n ((r+1)*s) by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold A
  rw [← add_mul]
  have e : r*s+i ≤ (r+1)*s := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (mem_range.mp hi).le _
  refine mul_le_mul ?_ (decreasing n e) (nonneg _ _) (by positivity)
  rw [Nat.succ_mul,Nat.cast_add,Nat.cast_add]
  exact add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg i)) _

theorem full_sum (n N : ℕ) (hN : n < N) :
    2 * (∑ j ∈ range N, A n j) = (n : ℝ) * n.centralBinom := by
  cases N with
  | zero => omega
  | succ K =>
    have h := congrArg (fun z : ℤ => (z : ℝ)) (weighted_choose n K (by omega))
    simpa only [A,C,Nat.centralBinom_eq_two_mul_choose,Int.cast_mul,Int.cast_sum,
      Int.cast_natCast,Int.cast_ofNat] using h

end Grid
end XXZ.PhaseThreeCount
