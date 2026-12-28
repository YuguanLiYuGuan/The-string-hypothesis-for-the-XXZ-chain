import AnnalsGibbs.ClaudeTBAStrip
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
The kernels of Section 4.4.  With C_c(k) = cosh(π c k), the kernel s_c(x) = sech(x/2c)/(4πc)
has transform 1/(2 C_c), and for 0 ≤ y < x the quotient C_y/C_x is the transform of the positive
probability density s_x(· + iπy) + s_x(· - iπy).  The diagonal kernel with transform
C_{c-d}/(2 C_c C_d) is the convolution of the two.  All kernels are finite positive measures,
so that identities between multipliers are identities between operators.
-/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Real Interval

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- s_c(x) = sech(x/2c) / (4πc). -/
def sP (c x : ℝ) : ℝ := 1 / (4 * π * c) * (Real.cosh (x / (2*c)))⁻¹

theorem sP_eq {c : ℝ} (hc : 0 < c) : sP c = sLine (π * c) := by
  funext x
  unfold sP sLine
  rw [show π / (2 * (π * c)) * x = x / (2*c) by field_simp]
  field_simp

theorem sP_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < sP c x := by
  rw [sP_eq hc]; exact sLine_pos (by positivity) x

theorem continuous_sP {c : ℝ} (hc : 0 < c) : Continuous (sP c) := by
  rw [sP_eq hc]; exact continuous_sLine _

theorem integrable_sP {c : ℝ} (hc : 0 < c) : Integrable (sP c) := by
  rw [sP_eq hc]; exact integrable_sLine (by positivity)

theorem sP_neg (c x : ℝ) : sP c (-x) = sP c x := by
  unfold sP; rw [neg_div, Real.cosh_neg]

/-- Shift of a horizontal line for a function with exponential decay in the strip. -/
theorem line_shift {F : ℂ → ℂ} {b C c : ℝ} (hc : 0 < c)
    (hd : ∀ w : ℂ, |w.im| ≤ |b| → DifferentiableAt ℂ F w)
    (hb : ∀ w : ℂ, |w.im| ≤ |b| → ‖F w‖ ≤ C * (Real.cosh (c * w.re))⁻¹) :
    ∫ u : ℝ, F (u + b * I) = ∫ u : ℝ, F u := by
  have him : ∀ y ∈ uIcc 0 b, |y| ≤ |b| := fun y hy => by
    have := abs_sub_left_of_mem_uIcc hy
    simpa using this
  have edge : ∀ y ∈ uIcc 0 b, Integrable fun u : ℝ => F (u + y * I) := by
    intro y hy
    have hc' : Continuous fun u : ℝ => F (u + y * I) := by
      refine continuous_iff_continuousAt.2 fun u => ?_
      have h1 := (hd (u + y * I) (by simpa using him y hy)).continuousAt
      exact ContinuousAt.comp (f := fun u : ℝ => (u:ℂ) + y * I) h1 (by fun_prop)
    refine ((integrable_sech hc.ne').const_mul C).mono' hc'.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    simpa using hb (u + y * I) (by simpa using him y hy)
  have hrect : ∀ R : ℝ, (∫ u in (-R)..R, F u) - (∫ u in (-R)..R, F (u + b * I)) +
      I • (∫ y in (0:ℝ)..b, F ((R:ℝ) + y * I)) - I • (∫ y in (0:ℝ)..b, F (((-R : ℝ) : ℂ) + y * I)) = 0 := by
    intro R
    have h := integral_boundary_rect_eq_zero_of_differentiableOn F ((-R : ℝ) : ℂ) (R + b * I) ?_
    · simpa using h
    · intro w hw
      have h2 := (mem_reProdIm.1 hw).2
      simp only [ofReal_im, add_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at h2
      exact (hd w (him _ h2)).differentiableWithinAt
  have side : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Tendsto (fun R : ℝ => ∫ y in (0:ℝ)..b, F (((σ * R : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
    intro σ hσ
    have h1 : Tendsto (fun R : ℝ => C * (Real.cosh (c * R))⁻¹ * |b - 0|) atTop (𝓝 0) := by
      have h2 : Tendsto (fun R : ℝ => Real.cosh (c * R)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc)
        filter_upwards [eventually_ge_atTop 0] with R hR
        exact (Real.self_le_sinh_iff.2 (mul_nonneg hc.le hR)).trans (Real.sinh_lt_cosh _).le
      have := (h2.inv_tendsto_atTop.const_mul C).mul_const |b - 0|
      simpa using this
    refine squeeze_zero_norm (fun R => ?_) h1
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have h3 := hb (((σ * R : ℝ) : ℂ) + y * I) (by simpa using him y (uIoc_subset_uIcc hy))
    refine h3.trans (le_of_eq ?_)
    have h4 : (((σ * R : ℝ) : ℂ) + y * I).re = σ * R := by simp
    rw [h4]
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [show c * (-1 * R) = -(c * R) by ring, Real.cosh_neg]
  have e0 := intervalIntegral_tendsto_integral (edge 0 left_mem_uIcc) tendsto_neg_atTop_atBot
    tendsto_id
  have eb := intervalIntegral_tendsto_integral (edge b right_mem_uIcc) tendsto_neg_atTop_atBot
    tendsto_id
  have hl := ((e0.sub eb).add ((side 1 (Or.inl rfl)).const_smul I)).sub
    ((side (-1) (Or.inr rfl)).const_smul I)
  have hz := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun R => by
    have := hrect R
    simp only [ofReal_zero, zero_mul, add_zero, one_mul, neg_one_mul, id]
    exact this.symm)
  simp only [smul_zero, add_zero, sub_zero, ofReal_zero, zero_mul] at hz
  exact (sub_eq_zero.1 hz).symm

/-- The transform of s: ∫ exp(ikw) s(w) dw = 1 / (2 cosh tk). -/
theorem fourier_sLine {t : ℝ} (ht : 0 < t) (k : ℝ) :
    ∫ w : ℝ, cexp (k * w * I) * sLine t w = 1 / (2 * Real.cosh (t * k)) := by
  have h := strip_shift (G := fun w => cexp (k * w * I)) (M := Real.exp (|k| * t)) ht
    (by fun_prop) (by fun_prop) (fun w hw => ?_) 0
  · have e : ∀ u : ℝ, (sLine t (0 - u) : ℂ) * (cexp (k * (u + t * I) * I) + cexp (k * (u - t * I) * I))
        = 2 * Real.cosh (t * k) * (cexp (k * u * I) * sLine t u) := by
      intro u
      have h1 : cexp (k * (u + t * I) * I) = cexp (k * u * I) * cexp (-(t * k)) := by
        rw [← Complex.exp_add]; congr 1; linear_combination (k:ℂ) * t * I_sq
      have h2 : cexp (k * (u - t * I) * I) = cexp (k * u * I) * cexp (t * k) := by
        rw [← Complex.exp_add]; congr 1; linear_combination -(k:ℂ) * t * I_sq
      rw [h1, h2, zero_sub, sLine_neg, ofReal_cosh, Complex.cosh]
      push_cast
      ring
    simp only [e] at h
    rw [integral_const_mul] at h
    have hp : (Real.cosh (t * k) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
    simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] at h
    field_simp
    linear_combination h
  · rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (k * w * I).re = - (k * w.im) := by simp
    rw [this]
    calc -(k * w.im) ≤ |k * w.im| := neg_le_abs _
      _ = |k| * |w.im| := abs_mul _ _
      _ ≤ |k| * t := by gcongr

/-- The continuation of s_c. -/
def sC (c : ℝ) (w : ℂ) : ℂ := 1 / (4 * π * c) * (Complex.cosh (w / (2*c)))⁻¹

theorem sC_ofReal (c x : ℝ) : sC c x = sP c x := by
  unfold sC sP
  push_cast
  ring

/-- The density s_x(w + iπy) + s_x(w - iπy) in real form. -/
def kap (y x w : ℝ) : ℝ := Real.cos (π * y / (2*x)) * Real.cosh (w / (2*x)) /
  (2 * π * x * (Real.sinh (w / (2*x)) ^ 2 + Real.cos (π * y / (2*x)) ^ 2))

section Strip
variable {y x : ℝ}

theorem angle_mem (hy : 0 ≤ y) (hx : y < x) : π * y / (2*x) ∈ Ico 0 (π/2) := by
  have hx0 : 0 < x := hy.trans_lt hx
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_pos, mul_lt_mul_of_pos_left hx Real.pi_pos]

theorem cos_angle_pos (hy : 0 ≤ y) (hx : y < x) : 0 < Real.cos (π * y / (2*x)) := by
  have h := angle_mem hy hx
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩

theorem cosh_re (w : ℂ) (x : ℝ) : (Complex.cosh (w / (2*x))).re =
    Real.cosh (w.re / (2*x)) * Real.cos (w.im / (2*x)) := by
  have h : w / (2*x) = ((w.re / (2*x) : ℝ) : ℂ) + ((w.im / (2*x) : ℝ) : ℂ) * I := by
    nth_rewrite 1 [← re_add_im w]
    push_cast; ring
  rw [h, cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos,
    ← ofReal_sin, ← ofReal_mul, ← mul_assoc, ← ofReal_mul, add_re, ofReal_re, re_ofReal_mul, I_re,
    mul_zero, add_zero]

theorem cosh_lower (hy : 0 ≤ y) (hx : y < x) {w : ℂ} (hw : |w.im| ≤ π * y) :
    Real.cosh (w.re / (2*x)) * Real.cos (π * y / (2*x)) ≤ ‖Complex.cosh (w / (2*x))‖ := by
  have hx0 : 0 < x := hy.trans_lt hx
  have h := angle_mem hy hx
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [cosh_re]
  refine mul_le_mul_of_nonneg_left ?_ (Real.cosh_pos _).le
  rw [← Real.cos_abs (w.im / (2*x)), abs_div, abs_of_pos (by positivity : 0 < 2*x)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [h.2, Real.pi_pos]) ?_
  gcongr

theorem cosh_ne (hy : 0 ≤ y) (hx : y < x) {w : ℂ} (hw : |w.im| ≤ π * y) :
    Complex.cosh (w / (2*x)) ≠ 0 := by
  intro h
  have h1 := cosh_lower hy hx hw
  rw [h, norm_zero] at h1
  exact absurd h1 (not_le.2 (mul_pos (Real.cosh_pos _) (cos_angle_pos hy hx)))

theorem sC_norm (hy : 0 ≤ y) (hx : y < x) {w : ℂ} (hw : |w.im| ≤ π * y) :
    ‖sC x w‖ ≤ 1 / (4 * π * x * Real.cos (π * y / (2*x))) * (Real.cosh (1 / (2*x) * w.re))⁻¹ := by
  have hx0 : 0 < x := hy.trans_lt hx
  have hc := cos_angle_pos hy hx
  have h1 := cosh_lower hy hx hw
  have hch := Real.cosh_pos (w.re / (2*x))
  unfold sC
  rw [norm_mul, norm_inv, norm_div, norm_one]
  have h2 : ‖(4 * π * x : ℂ)‖ = 4 * π * x := by
    rw [show (4 * π * x : ℂ) = ((4 * π * x : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h2, show 1 / (2*x) * w.re = w.re / (2*x) by ring]
  calc 1 / (4 * π * x) * ‖Complex.cosh (w / (2*x))‖⁻¹
      ≤ 1 / (4 * π * x) * (Real.cosh (w.re / (2*x)) * Real.cos (π * y / (2*x)))⁻¹ := by gcongr
    _ = _ := by field_simp

theorem kap_eq (hy : 0 ≤ y) (hx : y < x) (w : ℝ) :
    (kap y x w : ℂ) = sC x (w + ((π * y : ℝ) : ℂ) * I) + sC x (w - ((π * y : ℝ) : ℂ) * I) := by
  have hx0 : 0 < x := hy.trans_lt hx
  have hpy : |π * y| ≤ π * y := (abs_of_nonneg (by positivity)).le
  have h1 := cosh_ne hy hx (w := w + ((π * y : ℝ) : ℂ) * I) (by simpa using hpy)
  have h2 := cosh_ne hy hx (w := w - ((π * y : ℝ) : ℂ) * I) (by simpa using hpy)
  have e1 : ((w:ℂ) + ((π * y : ℝ) : ℂ) * I) / (2*x) =
      ((w / (2*x) : ℝ) : ℂ) + ((π * y / (2*x) : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : ((w:ℂ) - ((π * y : ℝ) : ℂ) * I) / (2*x) =
      ((w / (2*x) : ℝ) : ℂ) - ((π * y / (2*x) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  unfold sC kap
  rw [e1, e2]
  have hc := cos_angle_pos hy hx
  set u := w / (2*x)
  set θ := π * y / (2*x)
  rw [cosh_add, cosh_mul_I, sinh_mul_I] at h1 ⊢
  rw [cosh_sub, cosh_mul_I, sinh_mul_I] at h2 ⊢
  have h3 : ((Real.sinh u ^ 2 + Real.cos θ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sinh u ^ 2 + Real.cos θ ^ 2 ≠ 0)
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : Complex.cosh u ^ 2 = Complex.sinh u ^ 2 + 1 := Complex.cosh_sq u
  have h5 : Complex.sin θ ^ 2 = 1 - Complex.cos θ ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq (θ:ℂ)
  have h6 : (Complex.cosh u * Complex.cos θ + Complex.sinh u * (Complex.sin θ * I)) *
      (Complex.cosh u * Complex.cos θ - Complex.sinh u * (Complex.sin θ * I)) =
      Complex.sinh u ^ 2 + Complex.cos θ ^ 2 := by
    have h7 : (Complex.cosh u * Complex.cos θ + Complex.sinh u * (Complex.sin θ * I)) *
      (Complex.cosh u * Complex.cos θ - Complex.sinh u * (Complex.sin θ * I)) =
      Complex.cosh u ^ 2 * Complex.cos θ ^ 2 - Complex.sinh u ^ 2 * Complex.sin θ ^ 2 * I ^ 2 := by ring
    rw [h7, h4, h5, I_sq]; ring
  rw [← mul_add, inv_add_inv h1 h2, h6]
  push_cast at h3 ⊢
  field_simp
  ring

theorem kap_pos (hy : 0 ≤ y) (hx : y < x) (w : ℝ) : 0 < kap y x w := by
  have hx0 : 0 < x := hy.trans_lt hx
  have hc := cos_angle_pos hy hx
  have := Real.cosh_pos (w / (2*x))
  unfold kap
  positivity

theorem kap_neg (y x w : ℝ) : kap y x (-w) = kap y x w := by
  unfold kap
  rw [neg_div, Real.cosh_neg, Real.sinh_neg, neg_sq]

theorem continuous_kap (hy : 0 ≤ y) (hx : y < x) : Continuous (kap y x) := by
  have hx0 : 0 < x := hy.trans_lt hx
  have hc := cos_angle_pos hy hx
  have h1 : Continuous fun w : ℝ => Real.cos (π * y / (2*x)) * Real.cosh (w / (2*x)) := by fun_prop
  have h2 : Continuous fun w : ℝ => 2 * π * x *
      (Real.sinh (w / (2*x)) ^ 2 + Real.cos (π * y / (2*x)) ^ 2) := by fun_prop
  exact h1.div h2 fun w => by positivity

/-- The maximum is at w = 0. -/
theorem kap_le (hy : 0 ≤ y) (hx : y < x) (w : ℝ) :
    kap y x w ≤ 1 / (2 * π * x * Real.cos (π * y / (2*x))) := by
  have hx0 : 0 < x := hy.trans_lt hx
  have hc := cos_angle_pos hy hx
  have h1 := Real.one_le_cosh (w / (2*x))
  have h2 := Real.cosh_sq (w / (2*x))
  have h3 := Real.cos_sq_le_one (π * y / (2*x))
  unfold kap
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h4 : Real.cos (π * y / (2*x)) ^ 2 * Real.cosh (w / (2*x)) ≤
      Real.sinh (w / (2*x)) ^ 2 + Real.cos (π * y / (2*x)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), sq_nonneg (Real.cosh (w / (2*x)) - 1)]
  calc _ = 2 * π * x * (Real.cos (π * y / (2*x)) ^ 2 * Real.cosh (w / (2*x))) := by ring
    _ ≤ _ := by gcongr

theorem integrable_kap (hy : 0 ≤ y) (hx : y < x) : Integrable (kap y x) := by
  have hx0 : 0 < x := hy.trans_lt hx
  have hpy : |π * y| ≤ π * y := (abs_of_nonneg (by positivity)).le
  refine (((integrable_sech (c := 1 / (2*x)) (by positivity)).const_mul
    (1 / (4 * π * x * Real.cos (π * y / (2*x))))).const_mul 2).mono'
    (continuous_kap hy hx).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have h1 := sC_norm hy hx (w := w + ((π * y : ℝ) : ℂ) * I) (by simpa using hpy)
  have h2 := sC_norm hy hx (w := w - ((π * y : ℝ) : ℂ) * I) (by simpa using hpy)
  have h3 := norm_add_le (sC x (w + ((π * y : ℝ) : ℂ) * I)) (sC x (w - ((π * y : ℝ) : ℂ) * I))
  rw [← kap_eq hy hx, norm_real] at h3
  have e1 : ((w:ℂ) + ((π * y : ℝ) : ℂ) * I).re = w := by simp
  have e2 : ((w:ℂ) - ((π * y : ℝ) : ℂ) * I).re = w := by simp
  rw [e1] at h1
  rw [e2] at h2
  linarith

theorem differentiableAt_sC (hy : 0 ≤ y) (hx : y < x) {w : ℂ} (hw : |w.im| ≤ π * y) :
    DifferentiableAt ℂ (sC x) w := by
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.cosh (w / (2*x))) w := by fun_prop
  exact (h2.inv (cosh_ne hy hx hw)).const_mul (1 / (4 * π * x) : ℂ)

/-- The integrand exp(ikw) s_x(w). -/
def osc (x k : ℝ) (w : ℂ) : ℂ := cexp (k * w * I) * sC x w

theorem differentiableAt_osc (hy : 0 ≤ y) (hx : y < x) (k : ℝ) {w : ℂ} (hw : |w.im| ≤ π * y) :
    DifferentiableAt ℂ (osc x k) w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => cexp (k * w * I)) w := by fun_prop
  exact h1.mul (differentiableAt_sC hy hx hw)

theorem norm_osc_factor (k : ℝ) {b : ℝ} {w : ℂ} (hw : |w.im| ≤ b) :
    ‖cexp (k * w * I)‖ ≤ Real.exp (|k| * b) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : (k * w * I).re = - (k * w.im) := by simp
  rw [this]
  calc -(k * w.im) ≤ |k * w.im| := neg_le_abs _
    _ = |k| * |w.im| := abs_mul _ _
    _ ≤ |k| * b := mul_le_mul_of_nonneg_left hw (abs_nonneg k)

theorem osc_norm (hy : 0 ≤ y) (hx : y < x) (k : ℝ) {w : ℂ} (hw : |w.im| ≤ π * y) :
    ‖osc x k w‖ ≤ Real.exp (|k| * (π * y)) * (1 / (4 * π * x * Real.cos (π * y / (2*x))) *
      (Real.cosh (1 / (2*x) * w.re))⁻¹) := by
  have h : ‖osc x k w‖ = ‖cexp (k * w * I)‖ * ‖sC x w‖ := norm_mul _ _
  rw [h]
  exact mul_le_mul (norm_osc_factor k hw) (sC_norm hy hx hw) (norm_nonneg _) (Real.exp_pos _).le

/-- The constant in the exponential bound of the integrand. -/
theorem osc_bound (hy : 0 ≤ y) (hx : y < x) (k : ℝ) : ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ π * y →
    ‖osc x k w‖ ≤ C * (Real.cosh (1 / (2*x) * w.re))⁻¹ :=
  ⟨_, fun w hw => (osc_norm hy hx k hw).trans_eq (mul_assoc _ _ _).symm⟩

theorem integral_osc (hx : 0 < x) (k : ℝ) :
    ∫ u : ℝ, osc x k u = 1 / (2 * Real.cosh (π * x * k)) := by
  have h := fourier_sLine (t := π * x) (by positivity) k
  rw [← sP_eq hx] at h
  simp only [osc, sC_ofReal]
  exact h

theorem osc_shift (x k b w : ℝ) : cexp (k * w * I) * sC x (w + b * I) =
    (Real.exp (k * b) : ℂ) * osc x k (w + b * I) := by
  unfold osc
  rw [← mul_assoc, ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (-(k:ℂ) * b) * I_sq

theorem continuous_osc (hy : 0 ≤ y) (hx : y < x) {b : ℝ} (hb : |b| ≤ π * y) (k : ℝ) :
    Continuous fun u : ℝ => osc x k (u + b * I) := by
  have h : ContinuousOn (osc x k) {w | |w.im| ≤ π * y} := fun w hw =>
    (differentiableAt_osc hy hx k hw).continuousAt.continuousWithinAt
  have him : ∀ u : ℝ, |((u:ℂ) + b * I).im| ≤ π * y := fun u => by simpa using hb
  exact h.comp_continuous (by fun_prop) him

theorem integrable_osc (hy : 0 ≤ y) (hx : y < x) {b : ℝ} (hb : |b| ≤ π * y) (k : ℝ) :
    Integrable fun w : ℝ => osc x k (w + b * I) := by
  have hx0 : 0 < 1 / (2*x) := by have := hy.trans_lt hx; positivity
  obtain ⟨C, hC⟩ := osc_bound hy hx k
  refine Integrable.mono' (g := fun u : ℝ => C * (Real.cosh (1 / (2*x) * u))⁻¹)
    ((integrable_sech hx0.ne').const_mul C) (continuous_osc hy hx hb k).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  have h2 := hC (u + b * I) (by simpa using hb)
  have h3 : ((u:ℂ) + b * I).re = u := by simp
  rwa [h3] at h2

/-- The transform of s_x(· + ib) for |b| < πx. -/
theorem fourier_sC (hy : 0 ≤ y) (hx : y < x) {b : ℝ} (hb : |b| = π * y) (k : ℝ) :
    Integrable (fun w : ℝ => cexp (k * w * I) * sC x (w + b * I)) ∧
    ∫ w : ℝ, cexp (k * w * I) * sC x (w + b * I) =
      Real.exp (k * b) * (1 / (2 * Real.cosh (π * x * k))) := by
  have hx0 : 0 < x := hy.trans_lt hx
  obtain ⟨C, hC⟩ := osc_bound hy hx k
  have h := line_shift (F := osc x k) (b := b) (c := 1 / (2*x)) (C := C) (by positivity)
    (fun w hw => differentiableAt_osc hy hx k (hw.trans hb.le))
    (fun w hw => hC w (hw.trans hb.le))
  have hi := integrable_osc hy hx hb.le k
  constructor
  · simp only [osc_shift]; exact hi.const_mul _
  · simp only [osc_shift]
    rw [integral_const_mul, h, integral_osc hx0]

/-- The transform of the density is C_y / C_x. -/
theorem fourier_kap (hy : 0 ≤ y) (hx : y < x) (k : ℝ) :
    ∫ w : ℝ, cexp (k * w * I) * kap y x w =
      ((Real.cosh (π * y * k) / Real.cosh (π * x * k) : ℝ) : ℂ) := by
  have hpy : |π * y| = π * y := abs_of_nonneg (by positivity)
  obtain ⟨i1, h1⟩ := fourier_sC hy hx hpy k
  obtain ⟨i2, h2⟩ := fourier_sC hy hx (b := -(π * y)) (by rw [abs_neg, hpy]) k
  have e : ∀ w : ℝ, cexp (k * w * I) * kap y x w = cexp (k * w * I) * sC x (w + ((π * y : ℝ) : ℂ) * I)
      + cexp (k * w * I) * sC x (w + ((-(π * y) : ℝ) : ℂ) * I) := by
    intro w
    rw [kap_eq hy hx, mul_add, sub_eq_add_neg]
    push_cast
    ring_nf
  simp only [e]
  rw [integral_add i1 i2, h1, h2, Real.cosh_eq (π * y * k)]
  have hp : (Real.cosh (π * x * k) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  push_cast at hp ⊢
  rw [show (k:ℂ) * (π * y) = π * y * k by ring, show (k:ℂ) * -(π * y) = -(π * y * k) by ring]
  field_simp

end Strip

#print axioms fourier_kap
end XXZ.AnnalsGibbs.TBA.Plane
end
