import XXZ.PhaseFourGAngleMarginal

/-! Step 70 determinant §3 and §6 (19). Lower and upper bounds for the
two-point kernel which do not depend on the angular separation. -/
noncomputable section
open Real Set MeasureTheory
namespace XXZ.Step70.Angles

def logMinus (x : ℝ) := max (-log |x|) 0

def detX (x θ : ℝ) : ℂ := Complex.sinh (((x:ℂ) + θ*Complex.I)/2)^2

def logPair (θ ψ x y : ℝ) := log ‖detX x θ - detX y ψ‖

def pairBound (x y : ℝ) := log 4 + |x| + |y| + 2*logMinus (x-y)

theorem logMinus_nonneg (x : ℝ) : 0 ≤ logMinus x := le_max_right _ _

theorem pairBound_nonneg (x y : ℝ) : 0 ≤ pairBound x y := by
  have h4 := log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have hm := logMinus_nonneg (x-y)
  unfold pairBound
  positivity

theorem sinh_norm_ge (z : ℂ) : |z.re| ≤ ‖Complex.sinh z‖ := by
  have ha : |z.re| ≤ |sinh z.re| := by
    rcases le_total 0 z.re with h | h
    · rw [abs_of_nonneg h]
      exact (self_le_sinh_iff.mpr h).trans (le_abs_self _)
    · rw [abs_of_nonpos h]
      exact (neg_le_neg (sinh_le_self_iff.mpr h)).trans (neg_le_abs _)
  have hb := abs_norm_sub_norm_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at hb
  refine ha.trans ?_
  rw [sinh_eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),Complex.sinh,norm_div,
    Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right hb (by norm_num)

theorem sinh_norm_le (z : ℂ) : ‖Complex.sinh z‖ ≤ exp |z.re| := by
  rw [Complex.sinh,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
  linarith [exp_le_exp.mpr (le_abs_self z.re),exp_le_exp.mpr (neg_le_abs z.re)]

theorem diff_sinh_sq (z w : ℂ) :
    Complex.sinh z ^ 2 - Complex.sinh w ^ 2 =
      Complex.sinh (z-w) * Complex.sinh (z+w) := by
  rw [Complex.sinh_sub,Complex.sinh_add]
  linear_combination (Complex.sinh w)^2 * Complex.cosh_sq z -
    (Complex.sinh z)^2 * Complex.cosh_sq w

theorem detX_dist {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (θ ψ : ℝ) :
    |x-y|^2/4 ≤ ‖detX x θ - detX y ψ‖ ∧ ‖detX x θ - detX y ψ‖ ≤ exp (x+y) := by
  let z := ((x:ℂ) + θ*Complex.I)/2
  let w := ((y:ℂ) + ψ*Complex.I)/2
  have h1 : |(z-w).re| = |x-y|/2 := by
    simp [z,w,← sub_div,abs_div]
  have h2 : |(z+w).re| = (x+y)/2 := by
    simp [z,w,← add_div,abs_div,abs_of_nonneg (add_nonneg hx hy)]
  have hd : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith,by linarith⟩
  change |x-y|^2/4 ≤ ‖Complex.sinh z^2 - Complex.sinh w^2‖ ∧ _
  unfold detX
  rw [diff_sinh_sq,norm_mul]
  constructor
  · have h := mul_le_mul (sinh_norm_ge (z-w)) (sinh_norm_ge (z+w))
      (abs_nonneg _) (norm_nonneg _)
    rw [h1,h2] at h
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (x-y))]) h
  · have h := mul_le_mul (sinh_norm_le (z-w)) (sinh_norm_le (z+w))
      (norm_nonneg _) (exp_pos _).le
    rw [h1,h2,← exp_add] at h
    exact h.trans (exp_le_exp.mpr (by linarith))

theorem logPair_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) (θ ψ : ℝ) :
    |logPair θ ψ x y| ≤ pairBound x y := by
  obtain ⟨hl,hu⟩ := detX_dist hx hy θ ψ
  have hn := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h0 : 0 < |x-y|^2/4 := by positivity
  have ha := log_le_log h0 hl
  rw [log_div (by positivity) (by norm_num),log_pow,Nat.cast_ofNat] at ha
  have hb := log_le_log (h0.trans_le hl) hu
  rw [log_exp] at hb
  have h1 : -log |x-y| ≤ logMinus (x-y) := le_max_left _ _
  have h2 := logMinus_nonneg (x-y)
  rw [logPair,pairBound,abs_of_nonneg hx,abs_of_nonneg hy,abs_le]
  constructor <;> linarith [log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]

theorem logDetX_bound {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    |log ‖detX x θ‖| ≤ pairBound x 0 := by
  simpa [logPair,show detX 0 0 = 0 by simp [detX]] using
    logPair_bound hx.le le_rfl hx.ne' θ 0

end XXZ.Step70.Angles
