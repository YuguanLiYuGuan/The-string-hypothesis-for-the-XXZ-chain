import XXZ.PhaseFourMinorKernels
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Choosing the truncation order for arbitrary fixed powers n^P.
All estimates on k start at an explicit logarithmic threshold. -/
noncomputable section
open Real
namespace XXZ.Step70.Volume.Series

def terms (P x : ℝ) := ⌈P*log x / log 2⌉₊

theorem terms_error {x : ℝ} (P : ℝ) :
    (1/2:ℝ) ^ terms P x ≤ exp (-(P*log x)) := by
  rw [one_div,inv_pow,←show exp ((terms P x:ℝ) * log 2) = 2 ^ terms P x from by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)],←Real.exp_neg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp (Nat.le_ceil _)

theorem terms_rank {x P B : ℝ} {r : ℕ} (hp : 0 ≤ P) (hb : 1 ≤ B)
    (hl : (r:ℝ)*(P / log 2 + 1) ≤ log x) (hx : 1 ≤ log x) :
    ((r * terms P x : ℕ):ℝ) ≤ B * (log x)^2 := by
  have ht : (terms P x:ℝ) ≤ (P/log 2+1)*log x := by
    unfold terms
    refine (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hp (by linarith : 0 ≤ log x))
      (log_pos (by norm_num : (1:ℝ)<2)).le)).le.trans ?_
    rw [mul_div_right_comm,add_mul,one_mul]
    exact add_le_add le_rfl hx
  rw [Nat.cast_mul]
  calc
    _ ≤ (r:ℝ)*((P/log 2+1) * log x) := by gcongr
    _ ≤ (log x)^2 := by rw [←mul_assoc,sq];exact mul_le_mul_of_nonneg_right hl (by linarith)
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hb

end XXZ.Step70.Volume.Series
end
