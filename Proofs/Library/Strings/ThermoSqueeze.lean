import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact finite inequalities for the two sides of the canonical limit. -/
noncomputable section
namespace XXZ.StringsIX.Thermo
open Real Filter
open scoped Topology
variable {L m A δ p z q P C Z μ : ℝ}
set_option maxHeartbeats 900000

theorem mass_pos (hd : 0 < δ) (hL : 0 < L)
    (hm : δ ≤ A * exp (z*(m-L/2)-P) * (L+1)) : 0 < A :=
  pos_of_mul_pos_left
    (pos_of_mul_pos_left (hd.trans_le hm) (by linarith)) (exp_pos _).le

theorem upper (ha : 0 < A) (hL : 0 < L)
    (hm : A * exp (z*(m-L/2)-P) ≤ 1) :
    log A/L ≤ P/L - z*(m/L-1/2) := by
  have h := log_le_log (mul_pos ha (exp_pos _)) hm
  rw [log_one,log_mul ha.ne' (exp_pos _).ne',log_exp] at h
  field_simp
  linarith

theorem lower (hd : 0 < δ) (hL : 0 < L)
    (hm : δ ≤ A * exp (z*(m-L/2)-P) * (L+1))
    (herr : |P-p*L| ≤ C) (hz : |z| ≤ Z) (hmin : q ≤ p-z*(μ-1/2)) :
    q-Z*|m/L-μ|+(log δ-log (L+1)-C)/L ≤ log A/L := by
  have ha := mass_pos hd hL hm
  have h := log_le_log hd hm
  rw [log_mul (mul_pos ha (exp_pos _)).ne' (by positivity),
    log_mul ha.ne' (exp_pos _).ne',log_exp] at h
  have hdif : z*(m/L-μ) ≤ Z*|m/L-μ| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _))
  have hdif' : z*(m-L*μ) ≤ L*(Z*|m/L-μ|) := by
    rw [show z*(m-L*μ) = L*(z*(m/L-μ)) by field_simp]
    exact mul_le_mul_of_nonneg_left hdif hL.le
  rw [← mul_le_mul_iff_right₀ hL, mul_add,mul_div_cancel₀ _ hL.ne',mul_div_cancel₀ _ hL.ne']
  linarith only [h,hdif',mul_le_mul_of_nonneg_left hmin hL.le,(abs_le.mp herr).1]

theorem log_vanish (δ C : ℝ) :
    Tendsto (fun n : ℕ => (log δ - log ((n:ℝ)+1)-C) / n) atTop (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have e : Tendsto (fun n : ℕ => log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h
  have h₁ : Tendsto (fun n : ℕ => log δ / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Pi.sub_apply,sub_zero,sub_div] using ((h₁.sub e).sub h₂)

#print axioms lower
#print axioms upper
#print axioms log_vanish
end XXZ.StringsIX.Thermo
end
