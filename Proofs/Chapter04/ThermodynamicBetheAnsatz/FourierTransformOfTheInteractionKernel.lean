import AnnalsGibbs.ClaudeTBAGreen
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
The momentum kernels K_c(x) = sin(πc) / (2π (cosh x + cos πc)), 0 < c < 1, with transform
S_c(k) = sinh(πck)/sinh(πk), and the identities between K, s and 𝒟 used for the energy.
The derivative of K_c is the difference of the boundary values of one function holomorphic in
|Im w| < π.  Shifting the line of integration gives the transform up to a factor that does not
depend on c, and at c = 1/2 the kernel is s_{1/2}.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- K_c(x) = sin(πc) / (2π (cosh x + cos πc)). -/
def KK (c x : ℝ) : ℝ := Real.sin (π*c) / (2*π*(Real.cosh x + Real.cos (π*c)))

section KK
variable {c : ℝ}

theorem KK_den_pos (h0 : 0 < c) (h1 : c < 1) (x : ℝ) : 0 < Real.cosh x + Real.cos (π*c) := by
  have h2 := Real.one_le_cosh x
  have h3 : -1 < Real.cos (π*c) := by
    rw [← Real.cos_pi]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl ?_
    nlinarith [Real.pi_pos]
  linarith

theorem sin_pos' (h0 : 0 < c) (h1 : c < 1) : 0 < Real.sin (π*c) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem KK_pos (h0 : 0 < c) (h1 : c < 1) (x : ℝ) : 0 < KK c x := by
  have := KK_den_pos h0 h1 x
  have := sin_pos' h0 h1
  unfold KK; positivity

theorem KK_neg (c x : ℝ) : KK c (-x) = KK c x := by unfold KK; rw [Real.cosh_neg]

theorem continuous_KK (h0 : 0 < c) (h1 : c < 1) : Continuous (KK c) := by
  have h2 : Continuous fun x => 2*π*(Real.cosh x + Real.cos (π*c)) :=
    continuous_const.mul (Real.continuous_cosh.add continuous_const)
  exact continuous_const.div h2 fun x =>
    (mul_pos (by positivity : (0:ℝ) < 2*π) (KK_den_pos h0 h1 x)).ne'

/-- The maximum is K_c(0) = tan(πc/2)/(2π). -/
theorem KK_le (h0 : 0 < c) (h1 : c < 1) (x : ℝ) : KK c x ≤ KK c 0 := by
  have h2 := KK_den_pos h0 h1 0
  have h3 := sin_pos' h0 h1
  unfold KK
  rw [Real.cosh_zero] at h2 ⊢
  have := Real.one_le_cosh x
  gcongr

/-- sin/(1 + cos) increases on (0, π). -/
theorem KK_zero (h0 : 0 < c) (h1 : c < 1) : KK c 0 = Real.tan (π*c/2) / (2*π) := by
  have hc : 0 < Real.cos (π*c/2) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  unfold KK
  rw [Real.cosh_zero, Real.tan_eq_sin_div_cos]
  have e1 : Real.sin (π*c) = 2 * Real.sin (π*c/2) * Real.cos (π*c/2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have e2 : Real.cos (π*c) = 2 * Real.cos (π*c/2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  rw [e1, e2]
  field_simp
  ring

theorem KK_zero_mono {c' : ℝ} (h0 : 0 < c) (h : c ≤ c') (h1 : c' < 1) : KK c 0 ≤ KK c' 0 := by
  rw [KK_zero h0 (h.trans_lt h1), KK_zero (h0.trans_le h) h1]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Real.strictMonoOn_tan.monotoneOn ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;>
    nlinarith [Real.pi_pos, h0.trans_le h, h.trans_lt h1]

/-! ### The derivative -/

/-- The derivative of K_c. -/
def KK' (c x : ℝ) : ℝ :=
  -(Real.sin (π*c) * Real.sinh x) / (2*π*(Real.cosh x + Real.cos (π*c))^2)

theorem hasDerivAt_KK (h0 : 0 < c) (h1 : c < 1) (x : ℝ) : HasDerivAt (KK c) (KK' c x) x := by
  have h2 := KK_den_pos h0 h1 x
  have h3 : HasDerivAt (fun x => 2*π*(Real.cosh x + Real.cos (π*c))) (2*π*Real.sinh x) x :=
    ((Real.hasDerivAt_cosh x).add_const _).const_mul _
  have h4 := (hasDerivAt_const x (Real.sin (π*c))).div h3 (by positivity)
  refine h4.congr_deriv ?_
  unfold KK'
  field_simp
  ring

theorem KK'_eq (h0 : 0 < c) (h1 : c < 1) (w : ℝ) : (KK' c w : ℂ) =
    -(2 * π * Complex.I) * (sC 1 (w + ((π*c : ℝ) : ℂ) * Complex.I) ^ 2 -
      sC 1 (w - ((π*c : ℝ) : ℂ) * Complex.I) ^ 2) := by
  have hp := KK_den_pos h0 h1 w
  have hpc : |π*c| ≤ π*c := (abs_of_nonneg (by positivity)).le
  have n1 := cosh_ne h0.le h1 (w := w + ((π*c : ℝ) : ℂ) * Complex.I) (by simpa using hpc)
  have n2 := cosh_ne h0.le h1 (w := w - ((π*c : ℝ) : ℂ) * Complex.I) (by simpa using hpc)
  unfold sC KK'
  set A := Complex.cosh ((w + ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ))) with hA
  set B := Complex.cosh ((w - ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ))) with hB
  have hA2 : 2 * A ^ 2 = 1 + Complex.cosh (w + ((π*c : ℝ) : ℂ) * Complex.I) := by
    have := Complex.cosh_two_mul ((w + ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)))
    have h3 := Complex.cosh_sq ((w + ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)))
    rw [show 2 * ((w + ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ))) =
      w + ((π*c : ℝ) : ℂ) * Complex.I by push_cast; ring] at this
    rw [this, hA]; linear_combination h3
  have hB2 : 2 * B ^ 2 = 1 + Complex.cosh (w - ((π*c : ℝ) : ℂ) * Complex.I) := by
    have := Complex.cosh_two_mul ((w - ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)))
    have h3 := Complex.cosh_sq ((w - ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)))
    rw [show 2 * ((w - ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ))) =
      w - ((π*c : ℝ) : ℂ) * Complex.I by push_cast; ring] at this
    rw [this, hB]; linear_combination h3
  have hAB : 2 * A * B = Complex.cosh w + Complex.cos ((π*c : ℝ) : ℂ) := by
    have h3 := Complex.cosh_add ((w + ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)))
      ((w - ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)))
    have h4 := Complex.cosh_sub ((w + ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)))
      ((w - ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)))
    rw [show (w + ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)) +
      (w - ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)) = w by push_cast; ring] at h3
    rw [show (w + ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)) -
      (w - ((π*c : ℝ) : ℂ) * Complex.I) / (2 * ((1:ℝ):ℂ)) = ((π*c : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.cosh_mul_I] at h4
    rw [h3, h4]; ring
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I] at hA2
  rw [Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I] at hB2
  have hp' : Complex.cosh w + Complex.cos ((π*c : ℝ) : ℂ) ≠ 0 := by
    have : ((Real.cosh w + Real.cos (π*c) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast at this ⊢; exact this
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (((-(Real.sin (π*c) * Real.sinh w) / (2*π*(Real.cosh w + Real.cos (π*c))^2) : ℝ)) : ℂ) =
      -(Complex.sin ((π*c : ℝ) : ℂ) * Complex.sinh w) /
        (2*π*(Complex.cosh w + Complex.cos ((π*c : ℝ) : ℂ))^2) := by push_cast; ring
  rw [e, ← hAB]
  have key : A^2 - B^2 = Complex.sinh w * Complex.sin ((π*c : ℝ) : ℂ) * Complex.I := by
    linear_combination (1/2 : ℂ) * hA2 - (1/2 : ℂ) * hB2
  have h5 : (1 / (4 * π * ((1:ℝ):ℂ)) * A⁻¹)^2 - (1 / (4 * π * ((1:ℝ):ℂ)) * B⁻¹)^2 =
      -(A^2 - B^2) / (16 * π^2 * (A*B)^2) := by
    push_cast; field_simp; ring
  rw [h5, key]
  field_simp
  linear_combination (-(16:ℂ) * Complex.sin ((π*c : ℝ) : ℂ) * Complex.sinh w) * Complex.I_sq

/-! ### The transform -/

/-- The integrand exp(ikw) s_1(w)². -/
def osq (k : ℝ) (w : ℂ) : ℂ := Complex.exp (k * w * Complex.I) * sC 1 w ^ 2

theorem osq_bound (h0 : 0 < c) (h1 : c < 1) (k : ℝ) : ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ π*c →
    ‖osq k w‖ ≤ C * (Real.cosh (1 / (2*1) * w.re))⁻¹ := by
  set D := 1 / (4 * π * 1 * Real.cos (π * c / (2*1))) with hD
  have hDp : 0 < D := by have := cos_angle_pos h0.le h1; positivity
  refine ⟨Real.exp (|k| * (π*c)) * D ^ 2, fun w hw => ?_⟩
  have h2 := sC_norm h0.le h1 hw
  have h3 := norm_osc_factor k hw
  rw [← hD] at h2
  have h4 : (Real.cosh (1 / (2*1) * w.re))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have h5 : 0 < (Real.cosh (1 / (2*1) * w.re))⁻¹ := by positivity
  unfold osq
  rw [norm_mul, norm_pow]
  calc ‖Complex.exp (k * w * Complex.I)‖ * ‖sC 1 w‖^2
      ≤ Real.exp (|k| * (π*c)) * (D * (Real.cosh (1 / (2*1) * w.re))⁻¹)^2 := by gcongr
    _ = Real.exp (|k| * (π*c)) * D^2 * ((Real.cosh (1 / (2*1) * w.re))⁻¹ *
          (Real.cosh (1 / (2*1) * w.re))⁻¹) := by ring
    _ ≤ Real.exp (|k| * (π*c)) * D^2 * ((Real.cosh (1 / (2*1) * w.re))⁻¹ * 1) := by gcongr
    _ = _ := by rw [mul_one]

theorem differentiableAt_osq (h0 : 0 < c) (h1 : c < 1) (k : ℝ) {w : ℂ} (hw : |w.im| ≤ π*c) :
    DifferentiableAt ℂ (osq k) w := by
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (k * w * Complex.I)) w := by fun_prop
  exact h2.mul ((differentiableAt_sC h0.le h1 hw).pow 2)

theorem osq_shift (k b w : ℝ) : Complex.exp (k * w * Complex.I) * sC 1 (w + b * Complex.I) ^ 2 =
    (Real.exp (k * b) : ℂ) * osq k (w + b * Complex.I) := by
  unfold osq
  rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (-(k:ℂ) * b) * Complex.I_sq

theorem fourier_sq (h0 : 0 < c) (h1 : c < 1) {b : ℝ} (hb : |b| = π*c) (k : ℝ) :
    Integrable (fun w : ℝ => Complex.exp (k * w * Complex.I) * sC 1 (w + b * Complex.I) ^ 2) ∧
    ∫ w : ℝ, Complex.exp (k * w * Complex.I) * sC 1 (w + b * Complex.I) ^ 2 =
      Real.exp (k * b) * ∫ w : ℝ, osq k w := by
  obtain ⟨C, hC⟩ := osq_bound h0 h1 k
  have h := line_shift (F := osq k) (b := b) (c := 1 / (2*1)) (C := C) (by positivity)
    (fun w hw => differentiableAt_osq h0 h1 k (hw.trans hb.le))
    (fun w hw => hC w (hw.trans hb.le))
  have hcont : Continuous fun u : ℝ => osq k (u + b * Complex.I) := by
    have h : ContinuousOn (osq k) {w | |w.im| ≤ π*c} := fun w hw =>
      (differentiableAt_osq h0 h1 k hw).continuousAt.continuousWithinAt
    exact h.comp_continuous (by fun_prop) fun u => by simpa using hb.le
  have hi : Integrable fun w : ℝ => osq k (w + b * Complex.I) := by
    refine Integrable.mono' (g := fun u : ℝ => C * (Real.cosh (1 / (2*1) * u))⁻¹)
      ((integrable_sech (by norm_num)).const_mul C) hcont.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    have h2 := hC (u + b * Complex.I) (by simpa using hb.le)
    have h3 : ((u:ℂ) + b * Complex.I).re = u := by simp
    rwa [h3] at h2
  constructor
  · simp only [osq_shift]; exact hi.const_mul _
  · simp only [osq_shift]
    rw [integral_const_mul, h]

theorem KK_integrable (h0 : 0 < c) (h1 : c < 1) : Integrable (KK c) := by
  -- K_c is bounded by a multiple of sech(x/2)
  have h2 := sin_pos' h0 h1
  set m := 1 + Real.cos (π*c) with hm
  have hm0 : 0 < m := by have := KK_den_pos h0 h1 0; rwa [Real.cosh_zero] at this
  refine Integrable.mono' (g := fun x : ℝ => (1 / (2*π*(m/2))) * (Real.cosh (1 / 2 * x))⁻¹)
    ((integrable_sech (by norm_num)).const_mul _) (continuous_KK h0 h1).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (KK_pos h0 h1 x).le]
  have h3 : Real.cosh x = 2 * Real.cosh (1/2*x)^2 - 1 := by
    have h4 := Real.cosh_two_mul (1/2*x)
    have h5 := Real.cosh_sq (1/2*x)
    rw [show 2 * (1/2*x) = x by ring] at h4
    rw [h4]; linarith
  have h4 := Real.one_le_cosh (1/2*x)
  have h5 : m/2 * Real.cosh (1/2*x) ≤ Real.cosh x + Real.cos (π*c) := by
    have h6 := Real.cos_le_one (π*c)
    rw [h3]
    nlinarith [sq_nonneg (Real.cosh (1/2*x) - 1)]
  unfold KK
  calc _ ≤ 1 / (2*π*(m/2 * Real.cosh (1/2*x))) :=
        div_le_div₀ zero_le_one (Real.sin_le_one _) (by positivity) (by gcongr)
    _ = _ := by field_simp

theorem den_KK (h0 : 0 < c) (h1 : c < 1) : Den (KK c) :=
  ⟨continuous_KK h0 h1, KK_integrable h0 h1, fun x => (KK_pos h0 h1 x).le, _, KK_le h0 h1⟩

theorem KK_half (x : ℝ) : KK (1/2) x = sP (1/2) x := by
  unfold KK sP
  rw [show π * (1/2) = π/2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two, add_zero,
    show x / (2*(1/2)) = x by ring]
  field_simp
  ring

/-- Up to a factor independent of c, k K̂_c(k) is sinh(πck). -/
theorem fourier_KK_aux (h0 : 0 < c) (h1 : c < 1) (k : ℝ) :
    k * ∫ w : ℝ, Complex.exp (k * w * Complex.I) * KK c w =
      4 * π * Real.sinh (π*c*k) * ∫ w : ℝ, osq k w := by
  have hpc : |π*c| = π*c := abs_of_nonneg (by positivity)
  obtain ⟨i1, e1⟩ := fourier_sq h0 h1 hpc k
  obtain ⟨i2, e2⟩ := fourier_sq h0 h1 (b := -(π*c)) (by rw [abs_neg, hpc]) k
  have ed : ∀ w : ℝ, Complex.exp (k * w * Complex.I) * KK' c w =
      -(2 * π * Complex.I) * (Complex.exp (k * w * Complex.I) *
        sC 1 (w + ((π*c : ℝ) : ℂ) * Complex.I) ^ 2 -
      Complex.exp (k * w * Complex.I) * sC 1 (w + ((-(π*c) : ℝ) : ℂ) * Complex.I) ^ 2) := by
    intro w
    rw [KK'_eq h0 h1, show (w:ℂ) + ((-(π*c) : ℝ) : ℂ) * Complex.I =
      w - ((π*c : ℝ) : ℂ) * Complex.I by push_cast; ring]
    ring
  have hi' : Integrable fun w : ℝ => Complex.exp (k * w * Complex.I) * (KK' c w : ℂ) := by
    simp only [ed]; exact (i1.sub i2).const_mul _
  have h3 : ∫ w : ℝ, Complex.exp (k * w * Complex.I) * (KK' c w : ℂ) =
      -(2 * π * Complex.I) * (2 * Real.sinh (π*c*k)) * ∫ w : ℝ, osq k w := by
    simp only [ed]
    rw [integral_const_mul, integral_sub i1 i2, e1, e2, Real.sinh_eq,
      show k * (π*c) = π*c*k by ring, show k * -(π*c) = -(π*c*k) by ring]
    push_cast; ring
  have hexp : ∀ w : ℝ, ‖Complex.exp (k * w * Complex.I)‖ = 1 := fun w => by
    rw [show (k * w * Complex.I : ℂ) = ((k * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hce : Continuous fun w : ℝ => Complex.exp (k * w * Complex.I) := by fun_prop
  have hK : Integrable fun w : ℝ => Complex.exp (k * w * Complex.I) * (KK c w : ℂ) :=
    (KK_integrable h0 h1).ofReal.bdd_mul (c := 1) hce.aestronglyMeasurable
      (Eventually.of_forall fun w => (hexp w).le)
  have h4 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun w : ℝ => Complex.exp (k * w * Complex.I)) (v := fun w : ℝ => (KK c w : ℂ))
    (u' := fun w : ℝ => Complex.exp (k * w * Complex.I) * (k * Complex.I))
    (v' := fun w : ℝ => (KK' c w : ℂ))
    (fun w _ => by
      have h5 : HasDerivAt (fun w : ℝ => (k:ℂ) * w * Complex.I) (k * Complex.I) w := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := w)).const_mul (k:ℂ)).mul_const Complex.I
        simpa using this
      exact h5.cexp)
    (fun w _ => (hasDerivAt_KK h0 h1 w).ofReal_comp) hi'
    ((hK.mul_const (k * Complex.I)).congr (Eventually.of_forall fun w => by
      simp only [Pi.mul_apply]; ring)) hK
  rw [h3] at h4
  have h5 : ∫ w : ℝ, Complex.exp (k * w * Complex.I) * (k * Complex.I) * (KK c w : ℂ) =
      k * Complex.I * ∫ w : ℝ, Complex.exp (k * w * Complex.I) * KK c w := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  rw [h5] at h4
  linear_combination -Complex.I * h4 + ((k * ∫ w : ℝ, Complex.exp (k * w * Complex.I) * KK c w) -
    4 * π * Real.sinh (π*c*k) * (∫ w : ℝ, osq k w)) * Complex.I_sq

/-- S_c(k) = sinh(πck)/sinh(πk), with S_c(0) = c. -/
def Sh (c k : ℝ) : ℝ := if k = 0 then c else Real.sinh (π*c*k) / Real.sinh (π*k)

theorem ratio_tendsto (c : ℝ) :
    Tendsto (fun k => Real.sinh (π*c*k) / Real.sinh (π*k)) (𝓝[≠] 0) (𝓝 c) := by
  have h : ∀ a : ℝ, Tendsto (fun t : ℝ => t⁻¹ * Real.sinh (a*t)) (𝓝[≠] 0) (𝓝 a) := by
    intro a
    have h1 : HasDerivAt (fun t : ℝ => Real.sinh (a*t)) a 0 := by
      have h2 := ((hasDerivAt_id (0:ℝ)).const_mul a).sinh
      simpa using h2
    have h3 := h1.tendsto_slope_zero
    simpa using h3
  have h1 := (h (π*c)).div (h π) Real.pi_ne_zero
  rw [mul_div_cancel_left₀ c Real.pi_ne_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ (inv_ne_zero ht')]

/-- (4.20): the transform of K_c is S_c. -/
theorem fourier_KK (h0 : 0 < c) (h1 : c < 1) (k : ℝ) :
    ∫ w : ℝ, Complex.exp (k * w * Complex.I) * KK c w = (Sh c k : ℂ) := by
  have hne : ∀ k : ℝ, k ≠ 0 → ∫ w : ℝ, Complex.exp (k * w * Complex.I) * KK c w =
      ((Real.sinh (π*c*k) / Real.sinh (π*k) : ℝ) : ℂ) := by
    intro k hk
    have h2 := fourier_KK_aux h0 h1 k
    have h3 := fourier_KK_aux (c := 1/2) (by norm_num) (by norm_num) k
    have h4 := fourier_sLine (t := π * (1/2)) (by positivity) k
    rw [← sP_eq (by norm_num)] at h4
    simp only [KK_half] at h3
    rw [h4] at h3
    have hs : Real.sinh (π*k) = 2 * Real.sinh (π*(1/2)*k) * Real.cosh (π*(1/2)*k) := by
      rw [← Real.sinh_two_mul]; congr 1; ring
    have hs0 : Real.sinh (π*(1/2)*k) ≠ 0 := by
      rw [Ne, Real.sinh_eq_zero]; positivity
    have hc0 : Real.cosh (π*(1/2)*k) ≠ 0 := (Real.cosh_pos _).ne'
    rw [hs]
    push_cast at h2 h3 ⊢
    have hs1 : Complex.sinh (π*(1/2)*k) ≠ 0 := by
      have : ((Real.sinh (π*(1/2)*k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0
      push_cast at this; exact this
    have hc1 : Complex.cosh (π*(1/2)*k) ≠ 0 := by
      have : ((Real.cosh (π*(1/2)*k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc0
      push_cast at this; exact this
    have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hs1) hc1)]
    refine mul_left_cancel₀ hkc ?_
    have h5 : (k:ℂ) = 2 * Complex.cosh (π*(1/2)*k) * (4 * π * Complex.sinh (π*(1/2)*k) *
        ∫ w : ℝ, osq k w) := by
      have h6 : 2 * Complex.cosh (π*(1/2)*k) ≠ 0 := mul_ne_zero two_ne_zero hc1
      rw [← h3, mul_comm, mul_assoc, one_div, inv_mul_cancel₀ h6, mul_one]
    linear_combination (2 * Complex.sinh (π*(1/2)*k) * Complex.cosh (π*(1/2)*k)) * h2 -
      Complex.sinh (π*c*k) * h5
  by_cases hk : k = 0
  · subst hk
    have hD := den_KK h0 h1
    haveI := hD.finite
    have h2 := (continuous_charFun (μ := dens (KK c))).tendsto 0
    have h3 : Tendsto (charFun (dens (KK c))) (𝓝[≠] 0) (𝓝 (charFun (dens (KK c)) 0)) :=
      h2.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (charFun (dens (KK c))) (𝓝[≠] 0) (𝓝 ((c:ℝ):ℂ)) := by
      refine ((Complex.continuous_ofReal.tendsto c).comp (ratio_tendsto c)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [charFun_dens hD, hne t ht]; rfl
    rw [← charFun_dens hD, tendsto_nhds_unique h3 h4, Sh, ite_eq_left rfl]
  · rw [hne k hk, Sh, ite_eq_right hk]

end KK

/-! ### Identities between the kernels -/

/-- K_c, extended by zero outside 0 < c < 1.  K_0 vanishes. -/
def Kd (c x : ℝ) : ℝ := if 0 < c ∧ c < 1 then KK c x else 0

theorem Kd_of {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : Kd c = KK c := funext fun _ => ite_eq_left ⟨h0, h1⟩

theorem Kd_zero : Kd 0 = fun _ => 0 := funext fun _ => ite_eq_right fun h => lt_irrefl _ h.1

theorem den_Kd (c : ℝ) : Den (Kd c) := by
  by_cases h : 0 < c ∧ c < 1
  · rw [Kd_of h.1 h.2]; exact den_KK h.1 h.2
  · have : Kd c = fun _ => 0 := funext fun x => ite_eq_right h
    rw [this]; exact ⟨continuous_const, integrable_zero _ _ _, fun _ => le_rfl, 0, fun _ => le_rfl⟩

theorem charFun_Kd {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (k : ℝ) :
    charFun (dens (Kd c)) k = ((Sh c k : ℝ) : ℂ) := by
  rw [charFun_dens (den_Kd c)]
  rcases h0.eq_or_lt with rfl | h
  · rw [Kd_zero]; simp [Sh]
  · rw [Kd_of h h1]; exact fourier_KK h h1 k

theorem charFun_dens_add {f g : ℝ → ℝ} (hf : Den f) (hg : Den g) (k : ℝ) :
    charFun (dens fun x => f x + g x) k = charFun (dens f) k + charFun (dens g) k := by
  have hi : ∀ {f : ℝ → ℝ}, Den f →
      Integrable fun w : ℝ => Complex.exp (k * w * Complex.I) * (f w : ℂ) := fun {f} hf => by
    have hce : Continuous fun w : ℝ => Complex.exp (k * w * Complex.I) := by fun_prop
    refine hf.int.ofReal.bdd_mul (c := 1) hce.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [show (k * w * Complex.I : ℂ) = ((k * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [charFun_dens (hf.add hg), charFun_dens hf, charFun_dens hg, ← integral_add (hi hf) (hi hg)]
  exact integral_congr_ae (Eventually.of_forall fun w => by push_cast; ring)

theorem charFun_mcv {f : ℝ → ℝ} (hf : Den f) (ν : Measure ℝ) [IsFiniteMeasure ν] (k : ℝ) :
    charFun (dens (mcv ν f)) k = charFun ν k * charFun (dens f) k := by
  haveI := hf.finite
  rw [← conv_dens hf ν, charFun_conv]

theorem dens_ext {f g : ℝ → ℝ} (hf : Den f) (hg : Den g)
    (h : ∀ k, charFun (dens f) k = charFun (dens g) k) : f = g := by
  haveI := hf.finite
  haveI := hg.finite
  exact dens_inj hf hg (Measure.ext_of_charFun (funext h))

theorem sinh_ne {k : ℝ} (hk : k ≠ 0) : Real.sinh (π*k) ≠ 0 := by
  rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hk

/-- 2 C_c S_A = S_{A+c} + S_{A-c}. -/
theorem Sh_add (A c k : ℝ) : 2 * Ch c k * Sh A k = Sh (A+c) k + Sh (A-c) k := by
  unfold Sh Ch
  split_ifs with hk
  · subst hk; simp; ring
  · have := sinh_ne hk
    rw [show π*(A+c)*k = π*A*k + π*c*k by ring, show π*(A-c)*k = π*A*k - π*c*k by ring,
      Real.sinh_add, Real.sinh_sub]
    field_simp; ring

theorem Sh_one (k : ℝ) : Sh 1 k = 1 := by
  unfold Sh
  split_ifs with hk
  · rfl
  · rw [mul_one]; exact div_self (sinh_ne hk)

/-- C_{c-d} S_{c+d} = C_d S_d + C_c S_c. -/
theorem Sh_mul (c d k : ℝ) : Ch (c-d) k * Sh (c+d) k = Ch d k * Sh d k + Ch c k * Sh c k := by
  unfold Sh Ch
  split_ifs with hk
  · subst hk; simp; ring
  · have := sinh_ne hk
    have h1 := Real.cosh_sq (π*c*k)
    have h2 := Real.cosh_sq (π*d*k)
    rw [show π*(c+d)*k = π*c*k + π*d*k by ring, show π*(c-d)*k = π*c*k - π*d*k by ring,
      Real.sinh_add, Real.cosh_sub, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1
    linear_combination (Real.sinh (π*d*k) * Real.cosh (π*d*k)) * h1 +
      (Real.sinh (π*c*k) * Real.cosh (π*c*k)) * h2

/-- K_A = s_c * (K_{A+c} + K_{A-c}). -/
theorem Kd_step {A c : ℝ} (hc : 0 < c) (h : c ≤ A) (h1 : A + c < 1) (x : ℝ) :
    Kd A x = mcv (sM c) (Kd (A+c)) x + mcv (sM c) (Kd (A-c)) x := by
  refine congrFun (dens_ext (den_Kd A) (((den_Kd _).mcv _).add ((den_Kd _).mcv _)) fun k => ?_) x
  rw [charFun_dens_add ((den_Kd _).mcv _) ((den_Kd _).mcv _), charFun_mcv (den_Kd _),
    charFun_mcv (den_Kd _), charFun_sM hc, charFun_Kd (hc.le.trans h) (by linarith),
    charFun_Kd (by linarith) h1, charFun_Kd (by linarith) (by linarith), ← mul_add,
    ← Complex.ofReal_add, ← Sh_add, ← Complex.ofReal_mul]
  congr 1
  have := Ch_pos c k
  field_simp

/-- K_{1-α} = s_α + s_α * K_{1-2α}. -/
theorem Kd_first {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (x : ℝ) :
    Kd (1-α) x = sP α x + mcv (sM α) (Kd (1-2*α)) x := by
  refine congrFun (dens_ext (den_Kd _) ((den_sP h0).add ((den_Kd _).mcv _)) fun k => ?_) x
  rw [charFun_dens_add (den_sP h0) ((den_Kd _).mcv _), charFun_mcv (den_Kd _), ← sM_of h0,
    charFun_sM h0, charFun_Kd (by linarith) (by linarith), charFun_Kd (by linarith) (by linarith),
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  have h1 := Sh_add (1-α) α k
  rw [sub_add_cancel, Sh_one, show 1 - α - α = 1 - 2*α by ring] at h1
  have := Ch_pos α k
  generalize Sh (1-2*α) k = X at h1 ⊢
  field_simp
  linear_combination h1

/-- 𝒟_{c,d} * K_{c+d} = s_c * K_d + s_d * K_c. -/
theorem Kd_switch {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h1 : c + d < 1) (x : ℝ) :
    mcv (dM c d) (Kd (c+d)) x = mcv (sM c) (Kd d) x + mcv (sM d) (Kd c) x := by
  refine congrFun (dens_ext ((den_Kd _).mcv _) (((den_Kd _).mcv _).add ((den_Kd _).mcv _))
    fun k => ?_) x
  rw [charFun_dens_add ((den_Kd _).mcv _) ((den_Kd _).mcv _), charFun_mcv (den_Kd _),
    charFun_mcv (den_Kd _), charFun_mcv (den_Kd _), charFun_sM hc, charFun_sM hd,
    charFun_dM hc hd, charFun_Kd (by linarith) h1, charFun_Kd hd.le (by linarith),
    charFun_Kd hc.le (by linarith), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  have h2 := Sh_mul c d k
  have := Ch_pos c k
  have := Ch_pos d k
  field_simp
  linear_combination h2

/-! ### The solution of (I - 𝒦) g' = e₁ s_α -/

variable {α : ℝ} {N : ℕ∞}

/-- g'_j = σ_j K_{A_j}. -/
def gK (α : ℝ) (j : ℕ) : ℝ →ᵇ ℝ := (row α j).σ • (den_Kd (row α j).A).toB

theorem gK_apply (α : ℝ) (j : ℕ) (x : ℝ) : gK α j x = (row α j).σ * Kd (row α j).A x := rfl

theorem cvB_gK (ν : Measure ℝ) [IsFiniteMeasure ν] (j : ℕ) (x : ℝ) :
    cvB ν (gK α j) x = (row α j).σ * mcv ν (Kd (row α j).A) x := by
  unfold gK; rw [map_smul]; rfl

theorem IsLen.A_lt (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : (row α j).A < 1 := by
  have hI := (hL.adm h1 h2).inv j le_rfl
  have h3 := hI.det
  have h4 : (1:ℝ) ≤ (row α j).u := by exact_mod_cast u_pos α j h1
  have h5 : (1:ℝ) ≤ (row α j).v := by exact_mod_cast hI.v_pos
  have h6 := hI.c_pos
  have h7 := hI.c_le
  nlinarith

theorem gK_eq (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    KP α N (fun i y => gK α i y) j x = gK α j x - if j = 1 then sP α x else 0 := by
  have hI := (hL.adm h1 h2).inv j le_rfl
  have hc := hI.c_pos
  have hs := sg_sq α j
  have hA := hL.A_lt h1 h2
  have hAcd : (row α j).A = (row α j).c + (row α j).d := by unfold Step.d; ring
  rw [KP_KB hL h1 h2]
  -- the coupling to the left
  have eL : (if 2 ≤ j then ((row α j).σ * (row α (j-1)).σ) • cvB (sM (row α j).c) (gK α (j-1))
      else 0 : ℝ →ᵇ ℝ) x = (row α j).σ * (Kd (row α j).A x - (if j = 1 then sP α x else 0) -
        mcv (sM (row α j).c) (Kd (row α j).d) x) := by
    by_cases h3 : 2 ≤ j
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h4 : (i:ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.le_succ i) h2
      have e : (row α (i+1)).A + (row α (i+1)).c = (row α i).A := by
        rw [row_succ hL.le_half, Step.next_A, Step.next_c, max_add_min]; unfold Step.d; ring
      have h5 := hL.A_lt (show 1 ≤ i by omega) h4
      rw [← e] at h5
      have h6 := Kd_step hc hI.c_le h5 x
      rw [ite_eq_left h3, ite_eq_right (by omega), Nat.add_sub_cancel, h6, e]
      change (row α (i+1)).σ * (row α i).σ * cvB (sM (row α (i+1)).c) (gK α i) x = _
      rw [cvB_gK]
      have := sg_sq α i
      unfold Step.d
      linear_combination ((row α (i+1)).σ * mcv (sM (row α (i+1)).c) (Kd (row α i).A) x) * this
    · obtain rfl : j = 1 := by omega
      have h6 := Kd_first hL.pos hL.le_half x
      rw [ite_eq_right h3, ite_eq_left rfl]
      change (0:ℝ) = 1 * (Kd (1-α) x - sP α x - mcv (sM α) (Kd (1-α-α)) x)
      rw [show 1 - α - α = 1 - 2*α by ring, h6]; ring
  -- the coupling to the right and the diagonal
  have eR : (if (j:ℕ∞) < N then cvB (sM (row α (j+1)).c) (gK α (j+1)) else 0 : ℝ →ᵇ ℝ) x +
      (if (row α j).sw then cvB (dM (row α j).c (row α j).d) (gK α j) else 0 : ℝ →ᵇ ℝ) x =
        (row α j).σ * mcv (sM (row α j).c) (Kd (row α j).d) x := by
    rcases h2.eq_or_lt with h3 | h3
    · have hd := (hL.last j h3.symm).2
      rw [ite_eq_right h3.not_lt, ite_eq_right fun h : (row α j).sw => h.1.ne' hd, hd, Kd_zero]
      change (0:ℝ) + 0 = _ * ∫ _, (0:ℝ) ∂_
      simp
    · have hd := hL.d_pos j h1 h3
      rw [ite_eq_left h3, cvB_gK, row_succ hL.le_half]
      by_cases h4 : (row α j).d < (row α j).c
      · have h5 := Kd_switch hc hd (by rwa [← hAcd]) x
        rw [ite_eq_left (show (row α j).sw from ⟨hd, h4⟩), cvB_gK, Step.next_sw _ h4, hAcd, h5]
        dsimp only
        ring
      · rw [ite_eq_right fun h : (row α j).sw => h4 h.2, Step.next_not _ h4]
        change _ + (0:ℝ) = _
        rw [add_zero]
  unfold KB
  rw [add_apply, add_apply, eL, add_assoc, eR, gK_apply]
  split_ifs with h3
  · subst h3
    change (1:ℝ) * _ + 1 * _ = 1 * _ - _
    ring
  · ring

/-- Uniform bound: 0 ≤ K_{A_j} ≤ K_{1-α}(0). -/
theorem IsLen.A_le (hL : IsLen α N) : ∀ {j : ℕ}, 1 ≤ j → (j:ℕ∞) ≤ N → (row α j).A ≤ 1 - α
  | 0 => fun h => absurd h (by norm_num)
  | 1 => fun _ _ => le_rfl
  | j+2 => fun _ h2 => by
    have h3 : ((j+1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.le_succ _) h2
    have ih := hL.A_le (show 1 ≤ j+1 by omega) h3
    have hI := (hL.adm (show 1 ≤ j+1 by omega) h3).inv (j+1) le_rfl
    have hd := hL.d_pos (j+1) (by omega) (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) h2)
    have hc := hI.c_pos
    rw [row_succ hL.le_half, Step.next_A]
    unfold Step.d at hd ⊢
    exact max_le (by linarith) (by linarith)

theorem gK_abs (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    |gK α j x| ≤ KK (1-α) 0 := by
  have hI := (hL.adm h1 h2).inv j le_rfl
  have hA0 : 0 < (row α j).A := hI.c_pos.trans_le hI.c_le
  have hA := hL.A_lt h1 h2
  have hs : |(row α j).σ| = 1 := by rcases sg_cases α j with h | h <;> rw [h] <;> norm_num
  rw [gK_apply, abs_mul, hs, one_mul, Kd_of hA0 hA, abs_of_pos (KK_pos hA0 hA x)]
  exact (KK_le hA0 hA x).trans (KK_zero_mono hA0 (hL.A_le h1 h2) (by linarith [hL.pos]))

#print axioms fourier_KK
#print axioms gK_eq
#print axioms gK_abs
end XXZ.AnnalsGibbs.TBA.Plane
end
