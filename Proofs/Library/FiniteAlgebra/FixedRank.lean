import XXZ.PhaseThreeFixed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar part of (4), step61_fixed.md §§1–3.
After removing the outside bonds, the two tails in each middle block must
still be estimated by the matrix argument of §3. We sum those bounds over
the allowed outside words and absorb the ceiling and endpoint factors. -/

noncomputable section
open Real Filter Finset
namespace XXZ.Step61.Fixed

def B (n : ℕ) : ℕ := ⌈(n : ℝ) / 4 + (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
def v (n : ℕ) : ℝ := (0.498 - 6 * η) * n - 4

def outside (n : ℕ) : ℝ :=
  ∑ j ∈ range (⌊η * n⌋₊ + 1), (n.choose j : ℝ)

private theorem eta_pos : 0 < η := by norm_num [η]

/-- The rounding down of the cutoff costs nothing in the exponent. -/
theorem outside_le (n : ℕ) : outside n ≤ exp (η * n * log (exp 1 / η)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he := eta_pos
  have hη : log η ≤ 0 := Real.log_nonpos he.le (by norm_num [η])
  have hd := Nat.floor_le (mul_nonneg he.le hn)
  have hdn : ⌊η * n⌋₊ ≤ n := by
    exact Nat.cast_le.mp (hd.trans (mul_le_of_le_one_left hn (show η ≤ 1 by norm_num [η])))
  refine (Real.sum_choose_le_exp_pow hdn).trans ?_
  rw [log_div (exp_pos _).ne' he.ne', log_exp]
  generalize ⌊η * n⌋₊ = d at *
  rcases d.eq_zero_or_pos with rfl | hd'
  · rw [pow_zero, Real.one_le_exp_iff]
    exact mul_nonneg (mul_nonneg he.le hn) (by linarith)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hd'.trans_le hdn
  rw [← Real.log_le_iff_le_exp (by positivity), log_pow]
  have h := log_le_sub_one_of_pos (show 0 < η * n / d by positivity)
  have h' := mul_le_mul_of_nonneg_left h hd0.le
  rw [mul_sub, mul_div_cancel₀ _ hd0.ne', mul_one] at h'
  rw [show exp 1 / (d : ℝ) * n = exp 1 * (η * n / d) / η by
    field_simp, log_div (by positivity) he.ne', log_mul (exp_pos _).ne' (by positivity),
    log_exp]
  linarith [mul_le_mul_of_nonpos_right hd hη]

theorem eventually_B_le : ∀ᶠ n : ℕ in atTop, (B n : ℝ) ≤ 0.25001 * n := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 0.000005 by norm_num)),
    eventually_ge_atTop 200000] with n hr hn
  have hn' : (200000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  change (n : ℝ) ^ (-(1 / 3 : ℝ)) < 0.000005 at hr
  rw [show -(1 / 3 : ℝ) = 2 / 3 - 1 by norm_num,
    Real.rpow_sub_one hn0.ne', div_lt_iff₀ hn0] at hr
  unfold B
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)

def blockBound (n q : ℕ) : ℝ :=
  2 * exp (-β * v n) * 4 ^ q * (1 + 1 / 4) * lam ^ (3 * B n - 1)

private theorem blockBound_le {n q : ℕ} (hq : (q : ℝ) ≤ B n + η * n) :
    blockBound n q ≤
      exp (1 - β * v n + ((B n : ℝ) + η * n) * log 4 + (3 * B n : ℝ) * log lam) := by
  have hl := one_le_lam
  have hp : 0 < lam := zero_lt_one.trans_le hl
  have hq' := mul_le_mul_of_nonneg_right hq (log_nonneg (show (1 : ℝ) ≤ 4 by norm_num))
  have hb : ((3 * B n - 1 : ℕ) : ℝ) ≤ 3 * (B n : ℝ) := by
    exact_mod_cast Nat.sub_le (3 * B n) 1
  have hw := mul_le_mul_of_nonneg_right hb (log_nonneg hl)
  have hc : log (5 / 2) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  unfold blockBound
  rw [show 2 * exp (-β * v n) * (4 : ℝ) ^ q * (1 + 1 / 4) =
      5 / 2 * exp (-β * v n) * 4 ^ q by ring, ← Real.log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow]
  linarith only [hq', hw, hc]

private theorem exponent_le {n : ℕ} (hn : 200000 ≤ n)
    (hB : (B n : ℝ) ≤ 0.25001 * n) :
    2 * (η * n * log (exp 1 / η)) +
      (1 - β * v n + ((B n : ℝ) + η * n) * log 4 + (3 * B n : ℝ) * log lam) ≤
      (log 2 / 2 - 0.001) * n := by
  have hn' : (200000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he' := mul_le_mul_of_nonneg_right entropy_lt.le hn0
  have hg := mul_le_mul_of_nonneg_right (le_of_lt Real.log_two_gt_d9) hn0
  have h₁ := mul_le_mul_of_nonneg_right hB (log_nonneg one_le_lam)
  have h₂ := mul_le_mul_of_nonneg_right hB (log_nonneg (show (1 : ℝ) ≤ 4 by norm_num))
  have h₃ := mul_le_mul_of_nonneg_right log_lam_lt.le hn0
  have h₄ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)) hn0
  have hβ : β ≤ 9 / 4 - 1 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 4)
  unfold entropy at he'
  unfold v
  linarith only [hn', he', hg, h₁, h₂, h₃, h₄, hβ]

/-- Equation (4), conditional on the sum over blocks and the estimate for
each block after (5). The index can be the pair of outside words, and
`q i = B n - a + c` satisfies the displayed upper bound. -/
theorem eventually_rank_le :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (r : ℝ) (R : ι → ℝ) (q : ι → ℕ),
      (Fintype.card ι : ℝ) ≤ outside n ^ 2 →
      (∀ i, (q i : ℝ) ≤ B n + η * n) →
      (∀ i, R i ≤ blockBound n (q i)) →
      r ≤ ∑ i, R i →
      r ≤ exp ((log 2 / 2 - 0.001) * n) := by
  filter_upwards [eventually_ge_atTop 200000, eventually_B_le] with n hn hB
  intro ι _ r R q hcard hq hR hr
  let t := 1 - β * v n + ((B n : ℝ) + η * n) * log 4 + (3 * B n : ℝ) * log lam
  have hs : r ≤ ∑ _ : ι, exp t := hr.trans <|
    Finset.sum_le_sum fun i _ => (hR i).trans (blockBound_le (hq i))
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  have ho := hcard.trans (pow_le_pow_left₀ (show 0 ≤ outside n by unfold outside; positivity)
    (outside_le n) 2)
  refine hs.trans ((mul_le_mul_of_nonneg_right ho (exp_pos t).le).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  rw [Nat.cast_ofNat]
  exact exponent_le hn hB

end XXZ.Step61.Fixed
