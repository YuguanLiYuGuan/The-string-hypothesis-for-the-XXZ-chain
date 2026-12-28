import XXZ.ArithmeticGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Rational lower bounds for the ratios in §4 of the arithmetic notes.
To check each ratio, compare powers of rationals before applying the logarithm. -/
noncomputable section
namespace XXZ.Arithmetic

private theorem radius_upper : radius ≤ 777 / 500 := by
  have h : Real.sqrt 2 ≤ 14143 / 10000 := by rw [Real.sqrt_le_iff]; norm_num
  unfold radius
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · linarith

private theorem log_ratio {x : ℝ} {m n : ℕ} (hn : 0 < n) (hx : 1 < x)
    (h : x ^ m ≤ (2 : ℝ) ^ n) :
    (m : ℝ) / n ≤ Real.log 2 / Real.log x := by
  have h' := Real.log_le_log (pow_pos (lt_trans zero_lt_one hx) m) h
  rw [Real.log_pow, Real.log_pow] at h'
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (Real.log_pos hx)]
  exact h'.trans_eq (mul_comm _ _)

theorem percent_X :
    (3793 : ℝ) / 10000 ≤ Real.log (1 / (1 / 2 : ℝ)) /
      Real.log ((2 * radius) / (1 / 2)) := by
  rw [show 1 / (1 / 2 : ℝ) = 2 by norm_num]
  have h : 2 * radius / (1 / 2) ≤ 777 / 125 := by linarith [radius_upper]
  refine le_trans ?_ (log_ratio (m := 11) (n := 29) (by decide)
    (by linarith [one_le_two_radius]) ?_)
  · norm_num
  · refine le_trans (pow_le_pow_left₀ (by linarith [one_le_two_radius]) h 11) ?_
    norm_num

theorem percent_testFive :
    (1258 : ℝ) / 10000 ≤ Real.log (1 / (1 / 2 : ℝ)) /
      Real.log ((16 * radius ^ 4 + 12 * radius ^ 2 + 1) / (1 / 2)) := by
  rw [show 1 / (1 / 2 : ℝ) = 2 by norm_num]
  have h : (16 * radius ^ 4 + 12 * radius ^ 2 + 1) / (1 / 2) ≤ 987 / 4 := by
    have h0 : 0 ≤ radius := le_trans zero_le_one one_le_radius
    linarith [pow_le_pow_left₀ h0 radius_upper 2, pow_le_pow_left₀ h0 radius_upper 4]
  refine le_trans ?_ (log_ratio (m := 19) (n := 151) (by decide)
    (by linarith [one_le_five_bound]) ?_)
  · norm_num
  · refine le_trans (pow_le_pow_left₀ (by linarith [one_le_five_bound]) h 19) ?_
    norm_num

end XXZ.Arithmetic
