import XXZ.Step37PairMoments
import XXZ.Step37Pairs

/-! Step 61 fixed, §1. The first two moments of the number b of doubly
occupied pairs from step 37 give the exact second moment about n/4. -/

noncomputable section
open Real Finset Filter
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

variable {n : ℕ}

private lemma doubles_first (p : Pairing n) (hn : 2 ≤ n) :
    2 * (2 * (n:ℝ) - 1) * ∑ w, ((doubles p w).card : ℝ) =
      (n:ℝ) * (n - 1 : ℝ) * dimR n := by
  have h : n * (2*n-2).choose n = (n-1) * (n-1).centralBinom := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    rw [show 2*(m+1)-2 = 2*m by omega, Nat.add_sub_cancel,
      Nat.centralBinom_eq_two_mul_choose, mul_comm (m+1), Nat.choose_succ_right_eq,
      show 2*m-m = m by omega, mul_comm]
  rw [← Nat.cast_sum, pm_sum_doubles, h, dimR, ← Nat.centralBinom_eq_two_mul_choose]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hr : ((m:ℝ)+1) * (Nat.centralBinom (m+1) : ℝ) =
      2 * (2*(m:ℝ)+1) * (Nat.centralBinom m : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  rw [Nat.add_sub_cancel]
  push_cast
  linear_combination -(m:ℝ) * hr

private lemma doubles_second (p : Pairing n) (hn : 2 ≤ n) :
    4 * (2 * (n:ℝ) - 1) * (2 * (n:ℝ) - 3) * ∑ w, ((doubles p w).card : ℝ)^2 =
      (n:ℝ)^2 * (n - 1 : ℝ)^2 * dimR n := by
  have h : dimR n * ((n:ℝ) * (n - 1 : ℝ)) =
      4 * (2 * (n:ℝ) - 1) * (2 * (n:ℝ) - 3) * (Nat.centralBinom (n-2) : ℝ) := by
    have he := congrArg (fun u : ℕ => (u:ℝ)) (dim_relation hn)
    push_cast [Nat.cast_sub (show 3 ≤ 2*n by omega), Nat.cast_sub (show 1 ≤ 2*n by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at he
    exact he
  simp only [← Nat.cast_pow, ← Nat.cast_sum, sum_doubles_sq p hn]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  linear_combination -(n:ℝ) * (n - 1 : ℝ) * h

theorem doubles_centered (p : Pairing n) (hn : 2 ≤ n) :
    16 * (2 * (n:ℝ) - 1) * (2 * (n:ℝ) - 3) *
      ∑ w, (((doubles p w).card : ℝ) - n/4)^2 =
      (n:ℝ)^2 * (4 * (n:ℝ) - 5) * dimR n := by
  have he (w : Word n) : (((doubles p w).card : ℝ) - n/4)^2 =
      ((doubles p w).card : ℝ)^2 - ((n:ℝ)/2) * (doubles p w).card + (n:ℝ)^2/16 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have hd : (Fintype.card (Word n) : ℝ) = dimR n := by rw [sector_card]; rfl
  rw [hd]
  linear_combination 4 * doubles_second p hn -
    (4 * (n:ℝ) * (2 * (n:ℝ) - 3)) * doubles_first p hn

theorem doubles_centered_le (p : Pairing n) (hn : 2 ≤ n) :
    ∑ w, (((doubles p w).card : ℝ) - n/4)^2 ≤ (n:ℝ) * dimR n / 8 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ dimR n := by unfold dimR; positivity
  apply le_of_mul_le_mul_left _ (show 0 < 16 * (2 * (n:ℝ) - 1) * (2 * (n:ℝ) - 3) from
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
  rw [doubles_centered p hn]
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ 4*(n:ℝ)-3 by linarith) (sub_nonneg.mpr hn'))
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd)]

end XXZ.Step61.Fixed
