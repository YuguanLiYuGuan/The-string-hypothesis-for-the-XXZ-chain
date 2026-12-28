import XXZ.PhaseFourGAngleLogDistance
import XXZ.PhaseFourGAngleTerminal

/-! Step 70 determinant §6. The exact map of the terminal centres
and a common bound for its logarithmic distance. -/
noncomputable section
open Real Set MeasureTheory
namespace XXZ.Step70.Angles

def centerImage (p s : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^(p+s-1) * (2:ℝ)^(1-2*(s:ℝ)) * (1+cosh (s*x))

theorem detX_real (x : ℝ) : detX x 0 = ((sinh (x/2)^2 : ℝ) : ℂ) := by
  simp [detX]

theorem centerImage_dist (p s : ℕ) (x y : ℝ) :
    |centerImage p s x - centerImage p s y| =
     (2:ℝ)^(1-2*(s:ℝ)) * (2 * ‖detX (s*x) 0 - detX (s*y) 0‖) := by
  have he (z : ℝ) : cosh z = 1 + 2*sinh (z/2)^2 := by
    have h := cosh_two_mul (z/2)
    rw [mul_div_cancel₀ z two_ne_zero,cosh_sq] at h
    linarith
  rw [detX_real,detX_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    centerImage,centerImage,← mul_sub,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _),he,he,
    show 1+(1+2*sinh (s*x/2)^2) - (1+(1+2*sinh (s*y/2)^2)) =
      2*(sinh (s*x/2)^2 - sinh (s*y/2)^2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem logMinus_scale {s x : ℝ} (hs : 1 ≤ s) (hx : x ≠ 0) : logMinus (s*x) ≤ logMinus x := by
  have hs' : 0 < s := one_pos.trans_le hs
  have hl : |x| ≤ |s*x| := by
    rw [abs_mul,abs_of_pos hs']
    exact le_mul_of_one_le_left (abs_nonneg _) hs
  exact max_le_max (neg_le_neg (log_le_log (abs_pos.mpr hx) hl)) le_rfl

theorem logCenter_bound (p : ℕ) {s : ℕ} (hs : 0 < s)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    |log (|centerImage p s x - centerImage p s y|)| ≤ 2*(s:ℝ)*pairBound x y := by
  have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht : (s:ℝ)*x ≠ s*y := fun h => hne (mul_left_cancel₀ hs0.ne' h)
  have h1 := (mul_pos hs0 hx).le
  have h2 := (mul_pos hs0 hy).le
  have hn : 0 < ‖detX (s*x) 0 - detX (s*y) 0‖ :=
    lt_of_lt_of_le (by have := abs_pos.mpr (sub_ne_zero.mpr ht); positivity) (detX_dist h1 h2 0 0).1
  have h4 : log 4 = 2 * log 2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num,Nat.cast_ofNat] using (log_pow 2 2)
  have hp := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hm := logMinus_scale hs1 (sub_ne_zero.mpr hne)
  have hk := logPair_bound h1 h2 ht 0 0
  rw [pairBound,abs_of_nonneg h1,abs_of_nonneg h2,← mul_sub] at hk
  rw [centerImage_dist,log_mul (by positivity) (by positivity),log_rpow (by norm_num),
    log_mul (by norm_num) hn.ne',pairBound,abs_of_pos hx,abs_of_pos hy]
  rw [logPair] at hk
  have hn' := logMinus_nonneg (x-y)
  rw [abs_le] at hk ⊢
  constructor <;> nlinarith [hk.1,hk.2,mul_nonneg (sub_nonneg.mpr hs1) hn',
    mul_nonneg (sub_nonneg.mpr hs1) hp]

theorem centerDensity_bound {s : ℕ} (hs : 1 < s) (x : ℝ) :
    |centerDensity s x| ≤ (4*densityBound (1/2)/(s:ℝ)^2) * exp (-|x|) := by
  have hs' : 2 ≤ (s:ℝ) := by exact_mod_cast hs
  have ha : |1/(s:ℝ)| ≤ 1/2 := by
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) hs'
  have h := densityKernel_bound (show (1:ℝ)/2 ∈ Ico (0:ℝ) 1 by constructor <;> norm_num) ha x
  rw [abs_of_pos (by positivity : 0 < 1/(s:ℝ))] at h
  rw [centerDensity,abs_mul,abs_of_pos (by positivity : 0 < 4/(s:ℝ))]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/(s:ℝ))).trans_eq (by field_simp)

end XXZ.Step70.Angles
