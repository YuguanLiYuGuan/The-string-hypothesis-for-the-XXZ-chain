import XXZ.PhaseFourGAnglePotentialValues

/-! Step 68, step68_exact.md §3. The part left after removing the
linear growth of the logarithmic kernel has an absolutely summable
series in L¹, including at θ = 0. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

def logRemainder (θ x : ℝ) := |x|/2 - cylinderLog x θ

def logCosineMode (θ : ℝ) (n : ℕ) (x : ℝ) :=
  cos (((n+1:ℕ):ℝ)*θ) / ((n+1:ℕ):ℝ) * exp (-((n+1:ℕ):ℝ) * |x|)

private theorem logRemainder_eq (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    logRemainder θ x = -log ‖1-(exp (-|x|):ℂ)*Complex.exp (θ*Complex.I)‖ := by
  let r := exp (-|x|)
  let z := (r:ℂ)*Complex.exp (θ*Complex.I)
  have hr : r ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (abs_pos.mpr hx))⟩
  have he : ‖1-z‖^2 = r*(2*cosh x - 2*cos θ) := by
    have hu : r*(2*cosh x - 2*cos θ) = 1-2*r*cos θ+r^2 := by
      rw [← cosh_abs x,cosh_eq,show r = exp (-|x|) from rfl,exp_neg]
      field_simp
      ring
    rw [hu,Complex.sq_norm,Complex.normSq_apply]
    unfold z
    rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination r^2 * sin_sq_add_cos_sq θ
  have hne : 2*cosh x - 2*cos θ ≠ 0 := by
    rw [cylinderSinh_norm]
    exact (mul_pos (by norm_num) (pow_pos (cylinderSinh_pos hx θ) 2)).ne'
  have hlog : logRemainder θ x = -log ‖1-z‖ := by
    have hl := congrArg Real.log he
    rw [log_pow,Nat.cast_ofNat,log_mul hr.1.ne' hne,show r = exp (-|x|) from rfl,log_exp] at hl
    rw [logRemainder,cylinderLog]
    linarith
  exact hlog

private theorem disk_cos_sum {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (θ : ℝ) :
    HasSum (fun n : ℕ => r^n * cos (n*θ) / n) (-log ‖1-(r:ℂ)*Complex.exp (θ*Complex.I)‖) := by
  have hz : ‖(r:ℂ)*Complex.exp (θ*Complex.I)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1,
      Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hr.2
  have ht := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)
  rw [Complex.neg_re,Complex.log_re] at ht
  apply ht.congr_fun
  intro n
  rw [mul_pow,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast n,
    ← Complex.ofReal_mul,← Complex.ofReal_pow,Complex.div_ofReal_re,Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

private theorem without_zero {f : ℕ → ℝ} {c : ℝ} (h : HasSum f c) (h0 : f 0 = 0) :
    HasSum (fun n => f (n+1)) c := by
  have hh := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one,h0,sub_zero] at hh
  exact hh

private theorem logCosineMode_eq (θ x : ℝ) (n : ℕ) :
    exp (-|x|)^(n+1) * cos (((n+1:ℕ):ℝ)*θ) / ((n+1:ℕ):ℝ) = logCosineMode θ n x := by
  rw [logCosineMode,← exp_nat_mul,neg_mul,mul_neg,div_mul_eq_mul_div,mul_comm (exp _)]

theorem logRemainder_series (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun n => logCosineMode θ n x) (logRemainder θ x) := by
  have hr : exp (-|x|) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (abs_pos.mpr hx))⟩
  rw [logRemainder_eq θ hx]
  exact (without_zero (disk_cos_sum hr θ) (by simp)).congr_fun (fun n => (logCosineMode_eq θ x n).symm)

theorem cylinderLog_series (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    cylinderLog x θ = |x| / 2 - ∑' n : ℕ, logCosineMode θ n x := by
  rw [(logRemainder_series θ hx).tsum_eq,logRemainder]
  ring

theorem logCosineMode_zero_nonneg (n : ℕ) (x : ℝ) : 0 ≤ logCosineMode 0 n x := by
  simp only [logCosineMode,mul_zero,cos_zero]
  positivity

theorem logCosineMode_bound (θ : ℝ) (n : ℕ) (x : ℝ) :
    ‖logCosineMode θ n x‖ ≤ logCosineMode 0 n x := by
  simp only [logCosineMode,mul_zero,cos_zero,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_pos (exp_pos _),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (n+1))]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_cos_le_one _)
    (Nat.cast_nonneg (α:=ℝ) (n+1))) (exp_pos _).le

theorem logCosineMode_zero_integral (n : ℕ) :
    (∫ x, logCosineMode 0 n x) = 2/((n+1:ℕ):ℝ)^2 := by
  simp only [logCosineMode,mul_zero,cos_zero,integral_const_mul]
  rw [integral_comp_abs (f:=fun x => exp (-((n+1:ℕ):ℝ) * x)),
    integral_exp_mul_Ioi (neg_neg_of_pos (by positivity)),mul_zero,exp_zero]
  ring

theorem logCosineMode_zero_integrable (n : ℕ) : Integrable (logCosineMode 0 n) := by
  by_contra h
  have he := logCosineMode_zero_integral n
  rw [integral_undef h] at he
  exact (show 0 < 2/((n+1:ℕ):ℝ)^2 by positivity).ne he

theorem logCosineMode_zero_summable :
    Summable fun n : ℕ => ∫ x, logCosineMode 0 n x := by
  simp_rw [logCosineMode_zero_integral]
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))
  simpa only [← mul_div_assoc,mul_one] using h.mul_left 2

theorem logRemainder_zero_integrable : Integrable (logRemainder 0) := by
  have hn : Summable fun n : ℕ => ∫ x, ‖logCosineMode 0 n x‖ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (logCosineMode_zero_nonneg _ _)] using
      logCosineMode_zero_summable
  have ht := hasSum_integral_of_summable_integral_norm logCosineMode_zero_integrable hn
  have hc : (∫ x, ∑' n : ℕ, logCosineMode 0 n x) = ∫ x, logRemainder 0 x := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    exact (logRemainder_series 0 hx).tsum_eq
  have hp : 0 < ∫ x, logRemainder 0 x := by
    rw [← hc,← ht.tsum_eq]
    exact ht.summable.tsum_pos (fun n => integral_nonneg (logCosineMode_zero_nonneg n)) 0
      (by rw [logCosineMode_zero_integral]; positivity)
  by_contra h
  rw [integral_undef h] at hp
  exact lt_irrefl _ hp

theorem logRemainder_bound (θ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ‖logRemainder θ x‖ ≤ logRemainder 0 x := by
  have hθ := logRemainder_series θ hx
  have h0 := logRemainder_series 0 hx
  rw [← hθ.tsum_eq,← h0.tsum_eq]
  exact (norm_tsum_le_tsum_norm hθ.summable.norm).trans
    (hθ.summable.norm.tsum_le_tsum (fun n => logCosineMode_bound θ n x) h0.summable)

theorem logRemainder_integrable (θ : ℝ) : Integrable (logRemainder θ) := by
  refine logRemainder_zero_integrable.mono' ?_ ?_
  · unfold logRemainder cylinderLog
    fun_prop
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  exact logRemainder_bound θ hx

end XXZ.Step70.Angles
