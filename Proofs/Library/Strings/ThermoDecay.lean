import StringsIX.ThermoWindow
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Sum the exponential estimate over sectors. -/
noncomputable section
namespace XXZ.StringsIX.Ensemble
open Filter Finset Real
open scoped Topology
variable {p : ℕ → ℕ → ℝ} {ν ε : ℝ}

theorem sum_rate (A c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*(A*exp (-(c*n)))) atTop (𝓝 0) := by
  have he : exp (-c) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h₁ := tendsto_self_mul_const_pow_of_lt_one (exp_pos _).le he
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le he
  have h := (h₁.add h₂).const_mul A
  rw [add_zero,mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Pi.add_apply,←exp_nat_mul]
  rw [show (n:ℝ) * (-c) = -(c*n) by ring]
  ring

theorem sum_tail (hp : ∀ n m, 0 ≤ p n m) {A B c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < A) (hb : 0 < B)
    (h₁ : ∀ n m : ℕ, 0 < n → (m:ℝ)/n ≤ ν-ε → p n m ≤ A * exp (-(c*n)))
    (h₂ : ∀ n m : ℕ, 0 < n → ν+ε ≤ (m:ℝ)/n → p n m ≤ B * exp (-(d*n))) :
    Tendsto (fun n => outside p ν n ε) atTop (𝓝 0) := by
  have hs := (sum_rate A c hc).add (sum_rate B d hd)
  rw [add_zero] at hs
  refine squeeze_zero' (.of_forall fun n => outside_nonneg hp n ε) ?_ hs
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [← mul_add]
  refine (sum_le_card_nsmul (range (n+1)) _ (A * exp (-(c*n)) + B * exp (-(d*n))) ?_).trans_eq ?_
  · intro m _
    split
    · positivity
    rename_i he
    rcases le_or_gt ((m:ℝ)/n) (ν-ε) with h|h
    · exact (h₁ n m hn h).trans (le_add_of_nonneg_right (by positivity))
    have h' : ν+ε ≤ (m:ℝ)/n := by
      by_contra! hh
      exact he (abs_lt.mpr ⟨by linarith,by linarith⟩)
    exact (h₂ n m hn h').trans (le_add_of_nonneg_left (by positivity))
  · simp [nsmul_eq_mul,mul_add]

#print axioms sum_tail
end XXZ.StringsIX.Ensemble
end
