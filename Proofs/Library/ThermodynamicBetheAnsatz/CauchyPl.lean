import AnnalsGibbs.ClaudeTBACauchy
import AnnalsGibbs.ClaudeTBAResp
import Mathlib.Analysis.Fourier.Inversion

/-!
The second identity of (4.28).  A function with an integrable transform Φ such that cosh(bκ) Φ(κ) is
integrable continues to the strip |Im w| < b, and the mean of the continuation at x ± iy has the transform
cosh(yκ) Φ(κ), up to |y| = b.  The multipliers X_{D_j} of the table have this property with b = π c_j.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Smooth
open InnerProductSpace

section Extension
variable {Φ : ℝ → ℂ} {b : ℝ}

/-- (2π)⁻¹ ∫ Φ(κ) exp(-iκw) dκ. -/
def fext (Φ : ℝ → ℂ) (w : ℂ) : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ κ : ℝ, Φ κ * cexp (-(κ * w * I))

/-- The function with the transform cosh(yκ) Φ(κ). -/
def mulC (Φ : ℝ → ℂ) (y x : ℝ) : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ κ : ℝ, (Real.cosh (y * κ) : ℂ) * Φ κ * cexp (-(κ * x * I))

/-- cosh(bκ) Φ(κ) is integrable. -/
def Decay (b : ℝ) (Φ : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable Φ volume ∧ Integrable fun κ : ℝ => Real.cosh (b * κ) * ‖Φ κ‖

theorem norm_wave (κ : ℝ) (w : ℂ) : ‖cexp (-(κ * w * I))‖ = Real.exp (κ * w.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem exp_le_cosh {y b κ : ℝ} (h : |y| ≤ b) : Real.exp (κ * y) ≤ 2 * Real.cosh (b * κ) := by
  have h1 : κ * y ≤ |b * κ| := by
    calc κ * y ≤ |κ * y| := le_abs_self _
      _ = |κ| * |y| := abs_mul _ _
      _ ≤ |κ| * b := by gcongr
      _ ≤ |κ| * |b| := by gcongr; exact le_abs_self b
      _ = |b * κ| := by rw [abs_mul, mul_comm]
  have h2 := Real.exp_pos (-|b * κ|)
  rw [← Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_le_exp.2 h1]

theorem meas_wave (hΦ : AEStronglyMeasurable Φ volume) (w : ℂ) :
    AEStronglyMeasurable (fun κ : ℝ => Φ κ * cexp (-(κ * w * I))) volume := by
  have h : Continuous fun κ : ℝ => cexp (-(κ * w * I)) := by fun_prop
  exact hΦ.mul h.aestronglyMeasurable

theorem fext_int (hΦ : Decay b Φ) {w : ℂ} (hw : |w.im| ≤ b) : Integrable fun κ : ℝ => Φ κ * cexp (-(κ * w * I)) := by
  refine (hΦ.2.const_mul 2).mono' (meas_wave hΦ.1 w) (Eventually.of_forall fun κ => ?_)
  rw [norm_mul, norm_wave]
  calc ‖Φ κ‖ * Real.exp (κ * w.im) ≤ ‖Φ κ‖ * (2 * Real.cosh (b * κ)) := by gcongr; exact exp_le_cosh hw
    _ = _ := by ring

/-- The continuation is holomorphic in the open strip. -/
theorem fext_diff (hΦ : Decay b Φ) {w₀ : ℂ} (hw : |w₀.im| < b) : DifferentiableAt ℂ (fext Φ) w₀ := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (b - |w₀.im|) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have near : ∀ {w : ℂ}, dist w w₀ < ε → |w.im| ≤ b - ε := by
    intro w h1
    rw [Complex.dist_eq] at h1
    have a1 := (Complex.abs_im_le_norm (w - w₀)).trans_lt h1
    rw [Complex.sub_im] at a1
    linarith [abs_sub_abs_le_abs_sub w.im w₀.im]
  have hd : ∀ (κ : ℝ) (w : ℂ), HasDerivAt (fun w : ℂ => Φ κ * cexp (-(κ * w * I))) (Φ κ * (cexp (-(κ * w * I)) * (-(κ * I)))) w := by
    intro κ w
    have h1 : HasDerivAt (fun w : ℂ => -(κ * w * I)) (-(κ * I)) w := by
      have h2 := (hasDerivAt_id w).const_mul (-(κ * I) : ℂ)
      rw [mul_one] at h2
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change -((κ:ℂ) * w * I) = -(κ * I) * w
      ring
    exact (h1.cexp).const_mul _
  have hbd : ∀ (κ : ℝ) {w : ℂ}, dist w w₀ < ε →
      ‖Φ κ * (cexp (-(κ * w * I)) * (-(κ * I)))‖ ≤ 2 / ε * (Real.cosh (b * κ) * ‖Φ κ‖) := by
    intro κ w h1
    have h2 := near h1
    have h3 : 0 ≤ b - ε := (abs_nonneg _).trans h2
    have e1 : ‖(-(κ * I) : ℂ)‖ = |κ| := by rw [norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_wave, e1]
    have h4 : |κ| ≤ Real.exp (ε * |κ|) / ε := by
      rw [le_div_iff₀ hε0]
      linarith [Real.add_one_le_exp (ε * |κ|)]
    have h5 : κ * w.im ≤ (b - ε) * |κ| := by
      calc κ * w.im ≤ |κ * w.im| := le_abs_self _
        _ = |w.im| * |κ| := by rw [abs_mul, mul_comm]
        _ ≤ _ := by gcongr
    have h6 : Real.exp (κ * w.im) * |κ| ≤ 2 / ε * Real.cosh (b * κ) := by
      calc Real.exp (κ * w.im) * |κ| ≤ Real.exp ((b - ε) * |κ|) * (Real.exp (ε * |κ|) / ε) :=
            mul_le_mul (Real.exp_le_exp.2 h5) h4 (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (b * |κ|) / ε := by rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (2 * Real.cosh (b * κ)) / ε := by
            gcongr
            have h7 := exp_le_cosh (y := b) (b := b) (κ := |κ|) (by rw [abs_of_nonneg (by linarith)])
            rw [mul_comm] at h7
            refine h7.trans (le_of_eq ?_)
            rw [← Real.cosh_abs (b * κ), abs_mul, abs_of_nonneg (by linarith : 0 ≤ b)]
        _ = _ := by ring
    calc ‖Φ κ‖ * (Real.exp (κ * w.im) * |κ|) ≤ ‖Φ κ‖ * (2 / ε * Real.cosh (b * κ)) := by gcongr
      _ = _ := by ring
  have hF : AEStronglyMeasurable (fun κ : ℝ => Φ κ * (cexp (-(κ * w₀ * I)) * (-(κ * I)))) volume := by
    have h : Continuous fun κ : ℝ => cexp (-(κ * w₀ * I)) * (-(κ * I)) := by fun_prop
    exact hΦ.1.mul h.aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ) (x₀ := w₀) (s := ball w₀ ε)
    (F := fun w (κ : ℝ) => Φ κ * cexp (-(κ * w * I)))
    (F' := fun w (κ : ℝ) => Φ κ * (cexp (-(κ * w * I)) * (-(κ * I))))
    (bound := fun κ => 2 / ε * (Real.cosh (b * κ) * ‖Φ κ‖)) (ball_mem_nhds w₀ hε0)
    (Eventually.of_forall fun w => meas_wave hΦ.1 w) (fext_int hΦ hw.le) hF
    (Eventually.of_forall fun κ w h1 => hbd κ (mem_ball.1 h1)) (hΦ.2.const_mul _)
    (Eventually.of_forall fun κ w _ => hd κ w)
  exact (h.2.const_mul _).differentiableAt

/-- The mean of the continuation at x ± iy, up to the edges of the strip. -/
theorem fext_pair (hΦ : Decay b Φ) {y : ℝ} (hy : |y| ≤ b) (x : ℝ) :
    fext Φ (x + y * I) + fext Φ (x - y * I) = 2 * mulC Φ y x := by
  have i1 := fext_int hΦ (w := x + y * I) (by simpa using hy)
  have i2 := fext_int hΦ (w := x - y * I) (by simpa using hy)
  unfold fext mulC
  rw [← mul_add, ← integral_add i1 i2, mul_left_comm,
    ← integral_const_mul 2 (fun κ : ℝ => (Real.cosh (y * κ) : ℂ) * Φ κ * cexp (-(κ * x * I)))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
  change Φ κ * cexp (-(κ * (x + y * I) * I)) + Φ κ * cexp (-(κ * (x - y * I) * I)) =
    2 * ((Real.cosh (y * κ) : ℂ) * Φ κ * cexp (-(κ * x * I)))
  have e1 : cexp (-(κ * (x + y * I) * I)) = cexp (-(κ * x * I)) * cexp (y * κ) := by
    rw [← Complex.exp_add]; congr 1; linear_combination -(κ:ℂ) * y * I_sq
  have e2 : cexp (-(κ * (x - y * I) * I)) = cexp (-(κ * x * I)) * cexp (-(y * κ)) := by
    rw [← Complex.exp_add]; congr 1; linear_combination (κ:ℂ) * y * I_sq
  rw [e1, e2, ofReal_cosh, Complex.cosh]
  push_cast
  ring

theorem fext_conj (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ)) (w : ℂ) :
    fext Φ (starRingEnd ℂ w) = starRingEnd ℂ (fext Φ w) := by
  have e1 : starRingEnd ℂ (∫ κ : ℝ, Φ κ * cexp (-(κ * w * I))) =
      ∫ κ : ℝ, starRingEnd ℂ (Φ κ * cexp (-(κ * w * I))) :=
    (integral_conj (𝕜 := ℂ) (f := fun κ : ℝ => Φ κ * cexp (-(κ * w * I)))).symm
  have e2 : ∫ κ : ℝ, Φ κ * cexp (-(κ * starRingEnd ℂ w * I)) =
      ∫ κ : ℝ, Φ (-κ) * cexp (-(((-κ : ℝ) : ℂ) * starRingEnd ℂ w * I)) :=
    (integral_neg_eq_self (fun κ : ℝ => Φ κ * cexp (-(κ * starRingEnd ℂ w * I))) volume).symm
  have e3 : ∀ κ : ℝ, Φ (-κ) * cexp (-(((-κ : ℝ) : ℂ) * starRingEnd ℂ w * I)) = starRingEnd ℂ (Φ κ * cexp (-(κ * w * I))) := by
    intro κ
    have e4 : -(((-κ : ℝ) : ℂ) * starRingEnd ℂ w * I) = starRingEnd ℂ (-(κ * w * I)) := by
      rw [map_neg, map_mul, map_mul, conj_ofReal, conj_I]
      push_cast; ring
    rw [hs, e4, Complex.exp_conj, map_mul]
  unfold fext
  rw [map_mul, map_inv₀, conj_ofReal, e1, e2]
  simp only [e3]

/-- The function with the transform cosh(yκ) Φ(κ) is real and is the real part of the continuation. -/
theorem mulC_real (hΦ : Decay b Φ) (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ)) {y : ℝ} (hy : |y| ≤ b) (x : ℝ) :
    mulC Φ y x = ((fext Φ (x + y * I)).re : ℂ) := by
  have h := fext_pair hΦ hy x
  have e : (x - y * I : ℂ) = starRingEnd ℂ (x + y * I) := by simp [sub_eq_add_neg]
  rw [e, fext_conj hs, Complex.add_conj] at h
  have h2 : (2:ℂ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  rw [← h]; push_cast; ring

/-- The functions with transforms cosh(yκ) Φ(κ) depend continuously on (x,y) in the closed strip. -/
theorem mulC_cont (hΦ : Decay b Φ) : ContinuousOn (fun p : ℝ × ℝ => mulC Φ p.2 p.1) {p | |p.2| ≤ b} := by
  have key : ContinuousOn (fun p : ℝ × ℝ => ∫ κ : ℝ, (Real.cosh (p.2 * κ) : ℂ) * Φ κ * cexp (-(κ * p.1 * I))) {p | |p.2| ≤ b} := by
    refine continuousOn_of_dominated (bound := fun κ => Real.cosh (b * κ) * ‖Φ κ‖) (fun p _ => ?_) (fun p hp => ?_) hΦ.2 ?_
    · have h : Continuous fun κ : ℝ => (Real.cosh (p.2 * κ) : ℂ) := by fun_prop
      have h2 : Continuous fun κ : ℝ => cexp (-(κ * p.1 * I)) := by fun_prop
      exact (h.aestronglyMeasurable.mul hΦ.1).mul h2.aestronglyMeasurable
    · refine Eventually.of_forall fun κ => ?_
      rw [norm_mul, norm_mul, norm_wave, ofReal_im, mul_zero, Real.exp_zero, mul_one, norm_real,
        Real.norm_of_nonneg (Real.cosh_pos _).le]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.cosh_le_cosh, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_trans hp (le_abs_self b)) (abs_nonneg _)
    · refine Eventually.of_forall fun κ => Continuous.continuousOn ?_
      fun_prop
  exact continuousOn_const.mul key

/-- **Continuation from the axis.**  Let Φ be the transform of a real function with cosh(bκ) Φ(κ)
integrable, and let J be harmonic for |Im w| < b, zero on the axis, with normal derivative π X there,
X(x) = (2π)⁻¹ ∫ Φ(κ) e^{-iκx} dκ.  Then ∂_y J(x+iy) is π times the function with the transform
cosh(yκ) Φ(κ), and it extends continuously to the edges |y| = b. -/
theorem cauchy_fourier (hb : 0 < b) (hΦ : Decay b Φ) (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ)) {X : ℝ → ℝ}
    (hX : ∀ x : ℝ, fext Φ x = X x) {J : ℂ → ℝ} (hJ : HarmonicOnNhd J {w | |w.im| < b}) (h0 : ∀ x : ℝ, J x = 0)
    (h1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => J (x + y * I)) (π * X x) 0) (x : ℝ) {y : ℝ} (hy : |y| < b) :
    HasDerivAt (fun y : ℝ => J (x + y * I)) (π * (mulC Φ y x).re) y := by
  rw [mulC_real hΦ hs hy.le, ofReal_re]
  exact cauchy_holo hb (fun w hw => fext_diff hΦ hw) hX hJ h0 h1 x hy

end Extension

section Inversion
open Plane FourierTransform
variable {f : ℝ → ℝ}

/-- Fourier inversion with the transform ∫ e^{iκx} f(x) dx. -/
theorem fext_ft (hf : CI f) (h : Integrable (ft f)) (x : ℝ) : fext (ft f) x = f x := by
  have hπ := Real.pi_pos
  have h2π : (2 * π) ≠ 0 := by positivity
  set g : ℝ → ℂ := fun x => (f x : ℂ) with hg
  have hc : Continuous g := Complex.continuous_ofReal.comp hf.cont
  have hi : Integrable g := hf.int.ofReal
  have hF : ∀ ξ : ℝ, 𝓕 g ξ = ft f (-(2 * π) * ξ) := fun ξ => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, hg]
    congr 2
    push_cast; ring
  have hFi : Integrable (𝓕 g) := by
    have h1 : Integrable fun ξ : ℝ => ft f (-(2 * π) * ξ) := h.comp_mul_left' (by simpa using h2π)
    exact h1.congr (Eventually.of_forall fun ξ => (hF ξ).symm)
  have h2 := congrFun (hc.fourierInv_fourier_eq hi hFi) x
  rw [Real.fourierInv_eq'] at h2
  have h3 := Measure.integral_comp_mul_left (fun κ : ℝ => ft f κ * cexp (-(κ * x * I))) (-(2 * π))
  have h4 : ∫ ξ : ℝ, ft f (-(2 * π) * ξ) * cexp (-(((-(2 * π) * ξ : ℝ) : ℂ) * x * I)) =
      ∫ ξ : ℝ, cexp (((2 * π * inner ℝ ξ x : ℝ):ℂ) * I) • 𝓕 g ξ := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [smul_eq_mul]
    rw [hF, mul_comm]
    have e0 : inner ℝ ξ x = x * ξ := by rw [RCLike.inner_apply]; simp
    rw [e0]
    congr 2
    push_cast; ring
  rw [h4, h2] at h3
  unfold fext
  rw [abs_inv, abs_neg, abs_of_pos (by positivity : 0 < 2 * π)] at h3
  rw [Complex.real_smul, ofReal_inv] at h3
  exact h3.symm

theorem ft_symm (f : ℝ → ℝ) (κ : ℝ) : ft f (-κ) = starRingEnd ℂ (ft f κ) := by
  unfold ft
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change cexp (((-κ : ℝ) : ℂ) * x * I) * f x = starRingEnd ℂ (cexp (κ * x * I) * f x)
  rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I]
  congr 2
  push_cast; ring

theorem ft_cont (hf : Integrable f) : Continuous (ft f) := by
  unfold ft
  refine continuous_of_dominated (bound := fun x => |f x|) (fun κ => (ft_int hf κ).aestronglyMeasurable)
    (fun κ => Eventually.of_forall fun x => ?_) hf.abs (Eventually.of_forall fun x => by fun_prop)
  rw [norm_mul, norm_osc, one_mul, norm_real, Real.norm_eq_abs]

theorem ft_norm (hf : Integrable f) (κ : ℝ) : ‖ft f κ‖ ≤ ∫ x, |f x| := by
  refine norm_integral_le_of_norm_le hf.abs (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_osc, one_mul, norm_real, Real.norm_eq_abs]

/-- The transform of a derivative. -/
theorem ft_deriv {f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hf : Integrable f) (hf' : Integrable f') (κ : ℝ) :
    ft f' κ = -(κ * I) * ft f κ := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cexp (κ * x * I)) (κ * I * cexp (κ * x * I)) x := by
    intro x
    have h2 : HasDerivAt (fun x : ℝ => (κ * x * I : ℂ)) (κ * I) x := by
      have h3 := ((hasDerivAt_id x).ofReal_comp).const_mul (κ * I : ℂ)
      rw [ofReal_one, mul_one] at h3
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      change (κ * x * I : ℂ) = κ * I * x
      ring
    have h4 := h2.cexp
    rwa [mul_comm] at h4
  have i1 : Integrable fun x : ℝ => (κ * I * cexp (κ * x * I)) * (f x : ℂ) := by
    have := (ft_int hf κ).const_mul (κ * I : ℂ)
    exact this.congr (Eventually.of_forall fun x => by ring)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => cexp (κ * x * I))
    (v := fun x => (f x : ℂ)) (u' := fun x : ℝ => κ * I * cexp (κ * x * I)) (v' := fun x => (f' x : ℂ))
    (fun x _ => h1 x) (fun x _ => (hd x).ofReal_comp) (ft_int hf' κ) i1 (ft_int hf κ)
  unfold ft
  rw [h, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- The transform of a function with integrable derivatives up to the second order is integrable. -/
theorem ft_integrable (hf : SI f) : Integrable (ft f) := by
  obtain ⟨h0, f1, hd1, h1, f2, hd2, h2⟩ := hf 2
  have h2 : Axis.Reg volume f2 := h2
  have i0 : Integrable f := h0.int
  have i1 : Integrable f1 := h1.int
  have i2 : Integrable f2 := h2.int
  have e : ∀ κ, ft f2 κ = -(κ^2) * ft f κ := fun κ => by
    rw [ft_deriv hd2 i1 i2, ft_deriv hd1 i0 i1]
    linear_combination (κ:ℂ)^2 * ft f κ * I_sq
  refine ((integrable_inv_one_add_sq).const_mul ((∫ x, |f x|) + ∫ x, |f2 x|)).mono' (ft_cont i0).aestronglyMeasurable
    (Eventually.of_forall fun κ => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have a1 := ft_norm i0 κ
  have a2 := ft_norm i2 κ
  rw [e, norm_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, sq_abs] at a2
  linarith

end Inversion

section Table
open Plane
variable {α : ℝ} {N : ℕ∞}

theorem Ch_mono {x y : ℝ} (h : |x| ≤ |y|) (κ : ℝ) : Ch x κ ≤ Ch y κ := by
  unfold Ch
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_mul, abs_mul]
  gcongr

theorem Ch_prod_le {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (κ : ℝ) : Ch c κ * Ch d κ ≤ Ch (c+d) κ := by
  have h1 := two_Ch c d κ
  have h2 : Ch (c-d) κ ≤ Ch (c+d) κ := Ch_mono (by
    rw [abs_of_nonneg (by positivity : 0 ≤ c+d), abs_le]; constructor <;> linarith) κ
  nlinarith

theorem Ch_prod_ge (c d κ : ℝ) : Ch (c+d) κ ≤ 2 * (Ch c κ * Ch d κ) := by
  have h1 := two_Ch c d κ
  have h2 := Ch_pos (c-d) κ
  linarith

/-- C_x/C_y decays exponentially for x < y. -/
theorem Ch_ratio {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (κ : ℝ) : Ch x κ / Ch y κ ≤ sech (π * (y-x)) κ := by
  have h1 := Ch_prod_le hx (by linarith : 0 ≤ y - x) κ
  rw [add_sub_cancel] at h1
  have h2 := Ch_pos y κ
  have h3 := Ch_pos (y-x) κ
  have e : sech (π * (y-x)) κ = 1 / Ch (y-x) κ := by unfold sech Ch; rw [one_div]
  rw [e, div_le_div_iff₀ h2 h3]
  linarith

theorem Sh_ratio {x : ℝ} (h : |x| ≤ 1) (κ : ℝ) : |Sh x κ| ≤ Ch x κ / Ch 1 κ := by
  have h1 := Ch_pos 1 κ
  rw [le_div_iff₀ h1]
  unfold Sh
  by_cases hk : κ = 0
  · rw [ite_eq_left hk, hk]
    unfold Ch
    simpa using h
  rw [ite_eq_right hk, abs_div, Real.abs_sinh, Real.abs_sinh, div_mul_eq_mul_div]
  have h2 : 0 < |π * κ| := by have := Real.pi_pos; positivity
  rw [div_le_iff₀ (Real.sinh_pos_iff.2 h2)]
  have e1 : Ch 1 κ = Real.cosh |π * κ| := by unfold Ch; rw [mul_one, Real.cosh_abs]
  have e2 : Ch x κ = Real.cosh |π * x * κ| := by unfold Ch; rw [Real.cosh_abs]
  rw [e1, e2]
  have h3 : |π * x * κ| ≤ |π * κ| := by
    rw [show π * x * κ = x * (π * κ) by ring, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  have h4 : 0 ≤ Real.sinh (|π * κ| - |π * x * κ|) := Real.sinh_nonneg_iff.2 (by linarith)
  rw [Real.sinh_sub] at h4
  linarith

/-- The transform of the function X_{D_k}, for finite and infinite tables. -/
theorem ft_XDf (hL : IsLen α N) {k : ℕ} (h1 : 1 ≤ k) (h2 : (k:ℕ∞) ≤ N) {H : ℕ → ℝ → ℝ}
    (hH : ∀ j, 1 ≤ j → j ≤ k → CI (H j)) (x : ℝ) :
    CI (XDf α H k) ∧ ft (XDf α H k) x = XD α x (fun j => ft (H j) x) k := by
  have hA : Adm α k := hL.adm h1 h2
  obtain ⟨b1, b2⟩ := d_first_bound hA h1 le_rfl
  have hK2 : CI (KK2 α (row α k).d) := (ci_KK b1.le).add (ci_KK b2.le)
  have c1 := CI.conv (half_sP hA.pos) hK2
  have c2 : ∀ j ∈ Finset.range k, CI (Plane.conv (H (j+1)) (aker α k (j+1))) := fun j hj => by
    have h3 := Finset.mem_range.1 hj
    exact (hH (j+1) (by omega) (by omega)).conv_ci (aker_ci hA le_rfl (j+1))
  have c3 := CI.sum _ c2
  have e1 : ft (fDf α H k) x = fD α x (fun j => ft (H j) x) k := by
    unfold fDf
    rw [ft_add c1.int c3.int, ft_sum _ (fun j hj => (c2 j hj).int), ft_conv (den_sP hA.pos).ci.int hK2.int,
      ft_sP hA.pos, ft_KK2 b1 b2, fD_source hL x _ h1, Finset.sum_range_succ', ite_eq_right (by omega),
      add_zero]
    congr 1
    · have e2 : rs α x k 1 = -2 * Ch (row α k).d x * Sh α x := by
        rw [rs_le h1]
        change _ * (1 * Sh (1 - (1 - α)) x) = _
        rw [sub_sub_cancel, one_mul]
      rw [e2]; push_cast; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have h3 := Finset.mem_range.1 hj
      rw [ite_eq_left (by omega), ft_conv (hH (j+1) (by omega) (by omega)).int (aker_ci hA le_rfl (j+1)).int,
        ft_aker hA le_rfl]
  have hd : |(row α k).d| < 1 := by
    have hI := hA.inv k le_rfl
    have h4 := A_anti hA h1 le_rfl
    have h5 : (row α 1).A = 1 - α := rfl
    have h6 : (row α k).d = (row α k).A - (row α k).c := rfl
    have h7 := hI.d_nonneg
    have h8 := hI.c_pos
    have h9 := hA.pos
    rw [abs_lt]; constructor <;> linarith
  have c4 : CI (fDf α H k) := c1.add c3
  refine ⟨c4.add ((ci_KK hd.le).smul _), ?_⟩
  unfold XDf XD
  rw [ft_add c4.int ((ci_KK hd.le).smul _).int, ft_smul, ft_KK hd, e1]

/-- After an interchange at i < k the remainder A_k is smaller than A_i. -/
theorem A_lt_of_sw {J : ℕ} (hA : Adm α J) {i k : ℕ} (h : i < k) (h2 : k ≤ J) (hs : (row α i).sw) :
    (row α k).A < (row α i).A := by
  have h3 := A_anti hA (Nat.succ_le_of_lt h) h2
  have h4 : (row α (i+1)).A = max (row α i).c (row α i).d := by rw [row_succ hA.le_half, Step.next_A]
  have h5 : (row α i).d = (row α i).A - (row α i).c := rfl
  have h6 := hs.1
  have h7 := hs.2
  have h8 : max (row α i).c (row α i).d < (row α i).A := by
    rw [max_eq_left h7.le]; linarith
  change _ ≤ (row α (i+1)).A at h3
  linarith

open Classical in
/-- C_{c_k} X_{D_k} is integrable when Ĥ_k is: the other terms decay exponentially. -/
theorem XD_decay (hL : IsLen α N) {k : ℕ} (h1 : 1 ≤ k) (h2 : (k:ℕ∞) ≤ N) {H : ℕ → ℝ → ℝ}
    (hH : ∀ j, 1 ≤ j → j ≤ k → CI (H j)) (hk : Integrable (ft (H k))) :
    Decay (π * (row α k).c) (ft (XDf α H k)) := by
  have hπ := Real.pi_pos
  have hA : Adm α k := hL.adm h1 h2
  have hI := hA.inv k le_rfl
  have hc := hI.c_pos
  have hd := hI.d_nonneg
  have hAk : (row α k).c + (row α k).d = (row α k).A := by unfold Step.d; ring
  have hA1 : (row α k).A < 1 := by
    have h4 := A_anti hA h1 le_rfl
    have h5 : (row α 1).A = 1 - α := rfl
    linarith [hA.pos]
  have hα := hA.pos
  have hα2 := hA.le_half
  refine ⟨(ft_cont (ft_XDf hL h1 h2 hH 0).1.int).aestronglyMeasurable, ?_⟩
  set B : ℝ → ℝ := fun κ => 2 * sech (π * (1 - (row α k).A)) κ + ‖ft (H k) κ‖ +
    ∑ i ∈ Finset.range k, if 1 ≤ i ∧ (row α i).sw then
      2 * (∫ x, |H i x|) * sech (π * ((row α i).A - (row α k).A)) κ else 0 with hB
  have hBi : Integrable B := by
    have i1 := (integrable_sech (mul_pos hπ (by linarith : 0 < 1 - (row α k).A))).const_mul 2
    have i2 : Integrable fun κ => ∑ i ∈ Finset.range k, if 1 ≤ i ∧ (row α i).sw then
      2 * (∫ x, |H i x|) * sech (π * ((row α i).A - (row α k).A)) κ else 0 := by
      refine integrable_finsetSum _ fun i hi => ?_
      by_cases hs : 1 ≤ i ∧ (row α i).sw
      · simp only [ite_eq_left hs]
        have h3 := A_lt_of_sw hA (Finset.mem_range.1 hi) le_rfl hs.2
        exact (integrable_sech (mul_pos hπ (by linarith))).const_mul _
      · simp only [ite_eq_right hs]
        exact integrable_zero _ _ _
    exact (i1.add hk.norm).add i2
  have hmeas : AEStronglyMeasurable (fun κ : ℝ => Real.cosh (π * (row α k).c * κ) * ‖ft (XDf α H k) κ‖) volume := by
    have h3 : Continuous fun κ : ℝ => Real.cosh (π * (row α k).c * κ) := by fun_prop
    exact (h3.mul (ft_cont (ft_XDf hL h1 h2 hH 0).1.int).norm).aestronglyMeasurable
  refine hBi.mono' hmeas (Eventually.of_forall fun κ => ?_)
  have pC := Ch_pos (row α k).c κ
  have pD := Ch_pos (row α k).d κ
  have hcd : Ch (row α k).c κ * Ch (row α k).d κ ≤ Ch (row α k).A κ := by
    have := Ch_prod_le hc.le hd κ; rwa [hAk] at this
  have hedge : Ch (row α k).A κ / Ch 1 κ ≤ sech (π * (1 - (row α k).A)) κ :=
    Ch_ratio (by linarith) hA1.le κ
  have p1 := Ch_pos 1 κ
  -- the three kinds of terms
  have t1 : Ch (row α k).c κ * Ch (row α k).d κ * |Sh α κ / Ch α κ| ≤ sech (π * (1 - (row α k).A)) κ := by
    refine le_trans ?_ hedge
    have h3 := Sh_ratio (x := α) (by rw [abs_of_pos hα]; linarith) κ
    have h4 := Ch_pos α κ
    have h5 : |Sh α κ / Ch α κ| ≤ 1 / Ch 1 κ := by
      rw [abs_div, abs_of_pos h4, div_le_div_iff₀ h4 p1]
      rw [le_div_iff₀ p1] at h3
      linarith
    calc _ ≤ Ch (row α k).A κ * (1 / Ch 1 κ) := mul_le_mul hcd h5 (abs_nonneg _) (Ch_pos _ _).le
      _ = _ := by ring
  have t2 : Ch (row α k).c κ * |Sh (row α k).d κ| ≤ sech (π * (1 - (row α k).A)) κ := by
    refine le_trans ?_ hedge
    have h3 := Sh_ratio (x := (row α k).d) (by rw [abs_of_nonneg hd]; linarith) κ
    calc _ ≤ Ch (row α k).c κ * (Ch (row α k).d κ / Ch 1 κ) := mul_le_mul_of_nonneg_left h3 pC.le
      _ = Ch (row α k).c κ * Ch (row α k).d κ / Ch 1 κ := by ring
      _ ≤ _ := by gcongr
  have t3 : ∀ i ∈ Finset.range k, 1 ≤ i ∧ (row α i).sw →
      Ch (row α k).c κ * Ch (row α k).d κ * (‖ft (H i) κ‖ / (Ch (row α i).c κ * Ch (row α i).d κ)) ≤
        2 * (∫ x, |H i x|) * sech (π * ((row α i).A - (row α k).A)) κ := by
    intro i hi hs
    have h3 := A_lt_of_sw hA (Finset.mem_range.1 hi) le_rfl hs.2
    have h4 := ft_norm (hH i hs.1 (Finset.mem_range.1 hi).le).int κ
    have h5 : Ch (row α i).A κ ≤ 2 * (Ch (row α i).c κ * Ch (row α i).d κ) := by
      have := Ch_prod_ge (row α i).c (row α i).d κ
      rwa [show (row α i).c + (row α i).d = (row α i).A by unfold Step.d; ring] at this
    have h6 := Ch_ratio (x := (row α k).A) (by linarith) h3.le κ
    have p2 := Ch_pos (row α i).A κ
    have p3 := mul_pos (Ch_pos (row α i).c κ) (Ch_pos (row α i).d κ)
    have h7 : 0 ≤ ∫ x, |H i x| := integral_nonneg fun x => abs_nonneg _
    have h8 : ‖ft (H i) κ‖ / (Ch (row α i).c κ * Ch (row α i).d κ) ≤ 2 * (∫ x, |H i x|) / Ch (row α i).A κ := by
      rw [div_le_div_iff₀ p3 p2]
      calc ‖ft (H i) κ‖ * Ch (row α i).A κ ≤ (∫ x, |H i x|) * (2 * (Ch (row α i).c κ * Ch (row α i).d κ)) :=
            mul_le_mul h4 h5 p2.le h7
        _ = _ := by ring
    calc _ ≤ Ch (row α k).A κ * (2 * (∫ x, |H i x|) / Ch (row α i).A κ) :=
          mul_le_mul hcd h8 (by positivity) (Ch_pos _ _).le
      _ = 2 * (∫ x, |H i x|) * (Ch (row α k).A κ / Ch (row α i).A κ) := by ring
      _ ≤ _ := by gcongr
  -- the sum
  have hσ : ∀ i, ‖((row α i).σ : ℂ)‖ = 1 := fun i => by
    rcases sg_cases α i with h | h <;> rw [h] <;> simp
  rw [(ft_XDf hL h1 h2 hH κ).2]
  have nC : ∀ x : ℝ, ‖((Ch x κ : ℝ) : ℂ)‖ = Ch x κ := fun x => by
    rw [norm_real, Real.norm_of_nonneg (Ch_pos x κ).le]
  have r1 : ‖Rb α κ (fun j => ft (H j) κ) k‖ ≤ |Sh α κ / Ch α κ| + ∑ i ∈ Finset.range k,
      if 1 ≤ i ∧ (row α i).sw then ‖ft (H i) κ‖ / (Ch (row α i).c κ * Ch (row α i).d κ) else 0 := by
    unfold Rb
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    · rw [← ofReal_div, norm_real, Real.norm_eq_abs]
    · split_ifs with hs
      · rw [norm_div, norm_mul, norm_mul, hσ, one_mul, nC, nC]
      · rw [norm_zero]
  have r2 : ‖XD α κ (fun j => ft (H j) κ) k‖ ≤ Ch (row α k).d κ * ‖Rb α κ (fun j => ft (H j) κ) k‖ +
      ‖ft (H k) κ‖ / Ch (row α k).c κ + |Sh (row α k).d κ| := by
    unfold XD fD
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, nC]
    · rw [norm_div, norm_mul, hσ, one_mul, nC]
    · rw [norm_mul, hσ, one_mul, norm_real, Real.norm_eq_abs]
  have e0 : Real.cosh (π * (row α k).c * κ) = Ch (row α k).c κ := rfl
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.cosh_pos _).le, e0]
  have r3 := mul_le_mul_of_nonneg_left r2 pC.le
  refine r3.trans ?_
  have r4 := mul_le_mul_of_nonneg_left r1 (mul_pos pC pD).le
  have r5 : ∑ i ∈ Finset.range k, (Ch (row α k).c κ * Ch (row α k).d κ * if 1 ≤ i ∧ (row α i).sw then
      ‖ft (H i) κ‖ / (Ch (row α i).c κ * Ch (row α i).d κ) else 0) ≤
      ∑ i ∈ Finset.range k, if 1 ≤ i ∧ (row α i).sw then
        2 * (∫ x, |H i x|) * sech (π * ((row α i).A - (row α k).A)) κ else 0 := by
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hs : 1 ≤ i ∧ (row α i).sw
    · rw [ite_eq_left hs, ite_eq_left hs]; exact t3 i hi hs
    · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]
  rw [mul_add, Finset.mul_sum] at r4
  have r6 : Ch (row α k).c κ * (‖ft (H k) κ‖ / Ch (row α k).c κ) = ‖ft (H k) κ‖ := by field_simp
  rw [mul_add, mul_add, r6, ← mul_assoc]
  simp only [hB]
  linarith

/-- **The second identity of (4.28).**  Let J be harmonic for |y| < πc_k, zero for y = 0, with the normal
derivative π X_{D_k} there.  Then ∂_y J(x,y) = π C_{y/π} X_{D_k}(x) for |y| < πc_k, the function with the
transform cosh(yκ) X̂_{D_k}(κ), and the right-hand side is continuous up to the edges |y| = πc_k. -/
theorem planeX_continuation (hL : IsLen α N) {k : ℕ} (h1 : 1 ≤ k) (h2 : (k:ℕ∞) ≤ N) {H : ℕ → ℝ → ℝ}
    (hH : ∀ j, 1 ≤ j → j ≤ k → CI (H j)) (hk : Integrable (ft (H k))) {J : ℝ → ℝ → ℝ}
    (hJ : HarmonicOnNhd (fun w : ℂ => J w.re w.im) {w | |w.im| < π * (row α k).c})
    (h0 : ∀ x, J x 0 = 0) (hd : ∀ x, HasDerivAt (J x) (π * XDf α H k x) 0) :
    (∀ x y : ℝ, |y| < π * (row α k).c → HasDerivAt (J x)
      (π * (mulC (fun κ => XD α κ (fun j => ft (H j) κ) k) y x).re) y) ∧
    (∀ x y : ℝ, |y| ≤ π * (row α k).c → (mulC (fun κ => XD α κ (fun j => ft (H j) κ) k) y x).im = 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => mulC (fun κ => XD α κ (fun j => ft (H j) κ) k) p.2 p.1)
      {p | |p.2| ≤ π * (row α k).c} := by
  have eΦ : (fun κ => XD α κ (fun j => ft (H j) κ) k) = ft (XDf α H k) :=
    funext fun κ => (ft_XDf hL h1 h2 hH κ).2.symm
  have hX := (ft_XDf hL h1 h2 hH 0).1
  have hD := XD_decay hL h1 h2 hH hk
  have hb : 0 < π * (row α k).c := mul_pos Real.pi_pos (hL.c_pos h1 h2)
  have hs := ft_symm (XDf α H k)
  have hXi : Integrable (ft (XDf α H k)) := by
    refine hD.2.mono' hD.1 (Eventually.of_forall fun κ => ?_)
    have h3 := Real.one_le_cosh (π * (row α k).c * κ)
    have h4 := norm_nonneg (ft (XDf α H k) κ)
    nlinarith
  rw [eΦ]
  have e : ∀ v : ℝ, (fun y : ℝ => (fun w : ℂ => J w.re w.im) (v + y * I)) = J v := by
    intro v; funext y; simp
  refine ⟨fun x y hy => ?_, fun x y hy => ?_, mulC_cont hD⟩
  · have h3 := cauchy_fourier hb hD hs (fun x => fext_ft hX hXi x) hJ (fun v => by simpa using h0 v)
      (fun v => by rw [e]; exact hd v) x hy
    rw [e] at h3
    exact h3
  · rw [mulC_real hD hs hy, ofReal_im]

/-- (4.28) with the holes of the solution of (4.22), for every b, z, 0 < α ≤ 1/2 and every row of the finite
or infinite table. -/
theorem prop_4_6_continuation (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) {k : ℕ} (h1 : 1 ≤ k) (h2 : (k:ℕ∞) ≤ len α)
    {J : ℝ → ℝ → ℝ} (hJ : HarmonicOnNhd (fun w : ℂ => J w.re w.im) {w | |w.im| < π * (row α k).c})
    (hJ0 : ∀ x, J x 0 = 0) (hd : ∀ x, HasDerivAt (J x) (π * XDf α (fun j => (hole α b z j).fn) k x) 0) :
    (∀ x y : ℝ, |y| < π * (row α k).c → HasDerivAt (J x)
      (π * (mulC (fun κ => XD α κ (fun j => ft (hole α b z j).fn κ) k) y x).re) y) ∧
    (∀ x y : ℝ, |y| ≤ π * (row α k).c → (mulC (fun κ => XD α κ (fun j => ft (hole α b z j).fn κ) k) y x).im = 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => mulC (fun κ => XD α κ (fun j => ft (hole α b z j).fn κ) k) p.2 p.1)
      {p | |p.2| ≤ π * (row α k).c} := by
  have hc : ∀ j, CI (hole α b z j).fn := fun j =>
    ⟨(hole α b z j).fn.continuous, (hole α b z j).integrable, ‖(hole α b z j).fn‖,
      fun x => (hole α b z j).fn.norm_coe_le_norm x⟩
  exact planeX_continuation (isLen_len h0 h) h1 h2 (fun j _ _ => hc j) (ft_integrable (solution_si h0 h b z h1 h2).2.1)
    hJ hJ0 hd

end Table

#print axioms cauchy_fourier
#print axioms fext_ft
#print axioms XD_decay
#print axioms planeX_continuation
#print axioms prop_4_6_continuation
end XXZ.AnnalsGibbs.TBA.Smooth
