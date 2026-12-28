import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Numerical comparisons in step61_fixed.md §§3–5.
The tangent bound for log at 128/75 suffices to enclose log λ.
For arcosh we bound the logarithm in its definition from below. -/

noncomputable section
open Real
namespace XXZ.Step61.Fixed

def η : ℝ := 1 / 10000
def β : ℝ := log (9 / 4)
def lam : ℝ := (60 + √10705) / 96
def γ : ℝ := η ^ 2 * arcosh (499 / 498)
def C_M : ℝ := 4 * (7 / 2 - π ^ 2 / 3)

theorem beta_pos : 0 < β := log_pos (by norm_num : (1 : ℝ) < 9 / 4)

theorem one_le_lam : 1 ≤ lam := by
  unfold lam
  linarith [le_sqrt_of_sq_le (show (36 : ℝ) ^ 2 ≤ 10705 by norm_num)]

theorem weight : exp (β / 2) * cosh β = 97 / 48 := by
  unfold β
  rw [Real.exp_half, Real.exp_log (by norm_num), Real.cosh_log (by norm_num),
    show √((9 : ℝ) / 4) = 3 / 2 by rw [sqrt_eq_iff_eq_sq] <;> norm_num]
  norm_num

/-- The same upper bound holds for both signs and all the parameters in §6. -/
theorem weight_le {t s : ℝ} (ht : |t| ≤ 1) (hs : s ≤ 1) :
    exp (s * β / 2) * cosh (β * t) ≤ 97 / 48 := by
  rw [← weight]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (cosh_le_cosh.mpr ?_)
    (cosh_pos _).le (exp_pos _).le
  · linarith [mul_le_mul_of_nonneg_right hs beta_pos.le]
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht

theorem lam_eq : lam = (1 + 1 / 4 +
    √((1 - 1 / 4) ^ 2 + 4 * ((97 / 48) * √(1 / 4)) ^ 2)) / 2 := by
  rw [show √((1 : ℝ) / 4) = 1 / 2 by rw [sqrt_eq_iff_eq_sq] <;> norm_num,
    show (1 - 1 / 4 : ℝ) ^ 2 + 4 * (97 / 48 * (1 / 2)) ^ 2 = 10705 / 48 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold lam
  ring

theorem log_lam_lt : log lam < 0.532254 := by
  have h : 0 < lam := lt_of_lt_of_le zero_lt_one one_le_lam
  have h' : lam ≤ 1.702761 := by
    unfold lam
    linarith [show √10705 ≤ (103.465056 : ℝ) by rw [sqrt_le_iff]; norm_num]
  have ht := log_le_sub_one_of_pos (show 0 < lam / (2 ^ 7 / (3 * 5 ^ 2)) by positivity)
  rw [log_div h.ne' (by norm_num), log_div (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num), log_pow, log_pow] at ht
  norm_num at ht
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

def entropy : ℝ :=
  3 / 4 * log lam + (1 / 4 + η) * log 4 - (0.498 - 6 * η) * β +
    2 * η * log (exp 1 / η)

theorem entropy_lt : entropy < 0.34459 := by
  unfold entropy β η
  rw [log_div (by norm_num : (9 : ℝ) ≠ 0) (by norm_num), log_div (exp_pos _).ne' (by norm_num),
    log_exp, one_div (10000 : ℝ), log_inv, show (10000 : ℝ) = 10 ^ 4 by norm_num, log_pow,
    Real.log_ten_eq, Real.log_four_eq, show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
  norm_num
  linarith [log_lam_lt, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]

theorem gap : 0.34459 < log 2 / 2 - 0.001 := by linarith [Real.log_two_gt_d9]

theorem arcosh_gt : 0.0633 < arcosh (499 / 498) := by
  unfold Real.arcosh
  refine lt_trans ?_ (Real.log_lt_log (show (0 : ℝ) < 1 + 0.0654 by norm_num) ?_)
  · exact lt_trans (by norm_num) (lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 0.0654))
  · linarith [le_sqrt_of_sq_le
      (show (0.0634 : ℝ) ^ 2 ≤ (499 / 498 : ℝ) ^ 2 - 1 by norm_num)]

theorem γ_pos : 0 < γ := by
  unfold γ η
  exact mul_pos (by norm_num) (lt_trans (by norm_num) arcosh_gt)

theorem C_M_pos : 0 < C_M := by
  unfold C_M
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

theorem ratio_gt : 0.0000000015 < 2 * γ / C_M := by
  rw [lt_div_iff₀ C_M_pos]
  unfold C_M γ η
  nlinarith [arcosh_gt, Real.pi_gt_d6]

end XXZ.Step61.Fixed
