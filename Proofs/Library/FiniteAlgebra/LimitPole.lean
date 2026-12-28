import XXZ.PhaseThreeLimitBlocks
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The uniform error bound and the fixed-denominator leading term
of step61_count.md §7, for the explicit sum in (4).
The bounds here are independent of the existence of any branches. -/

noncomputable section
open Finset
namespace XXZ.PhaseThreeCount

theorem Grid.sum_bound (n N : ℕ) (hn : 0 < n) (hN : n < N) :
    ∑ j ∈ range N, C n j ≤ 5/2 * Real.sqrt n * n.centralBinom := by
  let m := ⌊Real.sqrt n⌋₊ + 1
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hm : (m : ℝ) ≤ 2 * Real.sqrt n := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ))]
  have low : ∑ j ∈ range m, C n j ≤ 2 * Real.sqrt n * n.centralBinom := by
    refine (sum_le_card_nsmul _ _ (n.centralBinom : ℝ) (fun j _ => ?_)).trans ?_
    · exact Nat.cast_le.mpr (Nat.choose_le_centralBinom (n+j) n)
    · rw [card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
  have high : ∑ j ∈ range N, C n (m+j) ≤
      1/2 * Real.sqrt n * n.centralBinom := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt n by positivity)
    rw [mul_assoc (2 : ℝ) (Real.sqrt n)]
    calc
      _ ≤ 2 * ∑ j ∈ range N, A n (m+j) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (nonneg n (m+j))
        rw [Nat.cast_add]
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        unfold m
        rw [Nat.cast_add,Nat.cast_one]
        exact (Nat.lt_floor_add_one _).le
      _ ≤ 2 * ∑ j ∈ range (m+N), A n j := by
        rw [sum_range_add]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg j) (nonneg n j)))) (by norm_num)
      _ = _ := by
        rw [full_sum n _ (by omega)]
        linear_combination -(n.centralBinom : ℝ) * Real.sq_sqrt (Nat.cast_nonneg n)
  have h : ∑ j ∈ range N, C n j ≤ ∑ j ∈ range (m+N), C n j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => nonneg _ _)
  rw [sum_range_add] at h
  linarith

/-- The positive sum in (4), with no factor involving the denominator. -/
def momentSum (n s : ℕ) : ℝ :=
  ∑ r ∈ range (n/s+1), (r : ℝ) * ((2*n).choose (n-r*s) : ℝ)

theorem Grid.sample (n s : ℕ) (hs : 0 < s) :
    ∑ r ∈ range (n/s+1), A n (r*s) = (s : ℝ) * momentSum n s := by
  rw [momentSum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have h : r*s ≤ n := (Nat.le_div_iff_mul_le hs).mp (mem_range_succ_iff.mp hr)
  rw [A,C,choose_plus n _ h,Nat.cast_mul]
  ring

theorem momentSum_bound (n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    |2 * (s : ℝ)^2 * momentSum n s - (n : ℝ) * n.centralBinom| ≤
      5 * s * Real.sqrt n * n.centralBinom := by
  let K := n/s+1
  have hk : n < K*s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
  have h₁ := Grid.left n s K hk
  have h₂ := Grid.right n s K
  unfold K at h₁ h₂
  rw [Grid.sample n s hs] at h₁ h₂
  have h₃ := Grid.full_sum n _ hk
  have h₄ := mul_le_mul_of_nonneg_left (Grid.sum_bound n _ hn hk) (Nat.cast_nonneg s)
  unfold K at h₃ h₄
  rw [abs_le]
  constructor <;> linarith

/-- The unscaled estimate of §7. -/
theorem momentSum_error (n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    |momentSum n s - (n : ℝ) * n.centralBinom / (2 * (s : ℝ)^2)| ≤
      5 * Real.sqrt n * n.centralBinom / (2 * s) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (s : ℝ)^2 by positivity)
  nth_rw 1 [← abs_of_pos (show 0 < 2 * (s : ℝ)^2 by positivity)]
  rw [← abs_mul,mul_sub,
    mul_div_cancel₀ _ (by positivity)]
  convert momentSum_bound n s hn hs using 1
  field_simp

end XXZ.PhaseThreeCount
