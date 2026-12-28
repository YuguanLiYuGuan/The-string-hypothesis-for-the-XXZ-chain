import XXZ.Paper93BHSHalf

/-! Multiply the recovered entry by a power of 1 + 4 (z-α)².
On the semicircle the resulting factor cancels the entire cost of
the singular denominators. At the evaluation point its norm is ≥ 1. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology
namespace XXZ.Paper93B.HS
variable {n : ℕ} {z α : ℂ} {f : ℂ → ℂ}

private lemma diameter_cost (hn : 0 < n) :
    Real.exp (200*n) * 2^(1+11*n) ≤ Real.exp (212*n) := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le
    (1+11*n)) (Real.exp_pos _).le).trans
  rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

private lemma circle_cost (hn : 0 < n) :
    (4 * Real.exp (100*n))^(1+11*n) ≤
      Real.exp (212*n + 5000*(n:ℝ)^2*(1/2)^2) := by
  have h : 4 ≤ Real.exp 2 := by
    have ht := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
    rw [←Real.exp_nat_mul] at ht
    norm_num at ht
    exact ht
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right h (Real.exp_pos (100*n)).le) (1+11*n)).trans
  rw [←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem weighted (hn : 0 < n) (hf : Differentiable ℂ f)
    (hi : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ Real.exp (200*n))
    (hc : ∀ w : ℂ, |w.re| ≤ 1/2 → w.re ≠ 0 →
      ‖f w‖ ≤ (Real.exp (100*n) / |w.re|)^(1+11*n))
    (ha : α.re = 0) (hz : ‖z-α‖ < 1/2) :
    ‖f z * weight (z-α)^(1+11*n)‖ ≤
      Real.exp (212*n + 3*(5000*(n:ℝ)^2)*‖z-α‖) := by
  let g (w : ℂ) := f w * weight (w-α)^(1+11*n)
  refine two_sides (f:=g) ha (by norm_num) (by positivity) ?_ ?_ ?_ hz
  · intro w _
    unfold g weight
    fun_prop
  · intro w hw hw'
    rw [show g w=f w * weight (w-α)^(1+11*n) from rfl,norm_mul,norm_pow]
    exact (mul_le_mul (hi w hw') (pow_le_pow_left₀ (norm_nonneg _) (weight_ball hw) _)
      (by positivity) (Real.exp_pos _).le).trans (diameter_cost hn)
  intro w hw hw'
  have hu := (abs_re_le_norm (w-α)).trans hw.le
  rw [sub_re,ha,sub_zero] at hu
  rw [show g w=f w * weight (w-α)^(1+11*n) from rfl,norm_mul,norm_pow,
    weight_circle hw,sub_re,ha,sub_zero]
  refine (mul_le_mul_of_nonneg_right (hc w hu hw') (by positivity)).trans ?_
  rw [←mul_pow,show Real.exp (100*n) / |w.re| * (4*|w.re|) = 4 * Real.exp (100*n) by
    rw [mul_left_comm,div_mul_cancel₀ _ (abs_ne_zero.mpr hw')]]
  exact circle_cost hn

/-- A strip of width 1/(256n) on each side of the imaginary axis. -/
theorem scalar_strip (hn : 0 < n) (hf : Differentiable ℂ f)
    (hi : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ Real.exp (200*n))
    (hc : ∀ w : ℂ, |w.re| ≤ 1/2 → w.re ≠ 0 →
      ‖f w‖ ≤ (Real.exp (100*n) / |w.re|)^(1+11*n))
    (hz : |z.re| ≤ 1/(256*n)) : ‖f z‖ ≤ Real.exp (271*n) := by
  let α : ℂ := z - z.re
  have ha : α.re = 0 := by simp [α]
  have he : z-α = (z.re : ℂ) := by simp [α]
  have hw : ‖z-α‖ = |z.re| := by rw [he,norm_real,Real.norm_eq_abs]
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 < (256:ℝ)*n := by positivity
  have hl : ‖z-α‖ < 1/2 := by
    rw [hw]
    exact hz.trans_lt ((div_lt_iff₀ h₂).mpr (by linarith))
  have h := weighted hn hf hi hc ha hl
  rw [norm_mul,norm_pow,hw,he] at h
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (weight_real z.re))).trans
    (h.trans (Real.exp_le_exp.mpr ?_))
  have ht := (le_div_iff₀ h₂).mp hz
  nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)]

end XXZ.Paper93B.HS
end
