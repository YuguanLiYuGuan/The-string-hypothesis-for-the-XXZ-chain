import AnnalsGibbs.ClaudeTBAMomEx
import AnnalsGibbs.ClaudeTBASmoothAx
import AnnalsGibbs.ClaudeTBACauchyPl
import Mathlib.Analysis.PSeries

/-!
The first identity of (4.14) in the Fourier variable (07_thermal.tex:134-149).  For the solution of
(4.2)-(4.4) with Δ ≥ 1 one has cosh(tk) X̂_{n+1}(k) = â_n(k) - Ĥ_n(k), for real k on the line and integer k
on the circle.  The function a_n - H_n has bounded integrable derivatives of every order, so its transform
is integrable on the line and summable on the circle, and Fourier inversion holds for C_y X_{n+1} up to
the edges |y| = t.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Real ContDiff

namespace XXZ.AnnalsGibbs.TBA.Axis
open Smooth

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ)

/-- (4.14) in the Fourier variable: cosh(t|k|) X̂_{n+1}(k) = â_n(k) - Ĥ_n(k), and for |y| < t the product
cosh(y|k|) X̂_{n+1}(k) is the transform of (C_y/C)(a_n - H_n). -/
theorem Heights.tr_XAx {H : ℕ → X → ℝ} (hH : ∀ n, Reg μ (H (n+1))) (n : ℕ) (k : Γ.ι) :
    ((Real.cosh (h.t * Γ.τ k) : ℝ) : ℂ) * Γ.tr (M.XAx H (n+2)) k = Γ.tr (M.a (n+1)) k - Γ.tr (H (n+1)) k ∧
    ∀ {y : ℝ}, |y| < h.t → ((Real.cosh (y * Γ.τ k) : ℝ) : ℂ) * Γ.tr (M.XAx H (n+2)) k =
      Γ.tr (conv μ (h.κ y) fun u => M.a (n+1) u - H (n+1) u) k := by
  have hF : Reg μ fun u => M.a (n+1) u - H (n+1) u := (Heights.row_reg M n).sub (hH n)
  have hs : Integrable M.S.s μ := M.S.int
  have e1 : M.XAx H (n+2) = fun x => 2 * conv μ M.S.s (fun u => M.a (n+1) u - H (n+1) u) x := by
    funext x
    rw [M.XAx_eq (by omega) (hH n).bm x, HalfKernel.cv_eq]; rfl
  have e2 : Γ.tr (M.XAx H (n+2)) k = ((1 / Real.cosh (h.t * Γ.τ k) : ℝ) : ℂ) *
      Γ.tr (fun u => M.a (n+1) u - H (n+1) u) k := by
    rw [e1, Γ.tr_smul, Γ.tr_conv hs hF.int, h.s_tr]
    push_cast; ring
  have hc : ((Real.cosh (h.t * Γ.τ k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  refine ⟨?_, fun {y} hy => ?_⟩
  · rw [e2, ← Γ.tr_sub (Heights.row_reg M n).int (hH n).int]
    push_cast at hc ⊢; field_simp
  · rw [e2, Γ.tr_conv (h.κ_reg hy).int hF.int, h.κ_tr hy]
    push_cast; ring

end General

/-! ### The line -/

section Line
open Plane
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ}

theorem Reg.ci {f : ℝ → ℝ} (h : Reg volume f) : CI f := ⟨h.cont, h.int, h.bdd⟩

/-- The transform e^{-y|κ|} of a_y is integrable. -/
theorem ft_aLine_int {y : ℝ} (hy : 0 < y) : Integrable (ft (aLine y)) := by
  have h1 : ft (aLine y) = fun κ : ℝ => ((Real.exp (-(y * |κ|)) : ℝ) : ℂ) := funext fun κ => fourier_aLine hy κ
  rw [h1]
  have h2 : Integrable fun x : ℝ => Real.exp (-|x|) := by
    refine (laplace_transform 0).1.norm.congr (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp
  have h3 : Integrable fun κ : ℝ => Real.exp (-(y * |κ|)) :=
    (h2.comp_mul_left' hy.ne').congr (Eventually.of_forall fun κ => by simp only [abs_mul, abs_of_pos hy])
  exact h3.ofReal

/-- **(4.14) at Δ = 1 in the Fourier variable.**  Let l, T solve (4.2)-(4.4) and H_n = q_n T_n.  Then
cosh(k) X̂_{n+1}(k) = â_n(k) - Ĥ_n(k) for real k, this function is integrable, and Fourier inversion holds for |y| ≤ 1:
(2π)⁻¹ ∫ cosh(yk) X̂_{n+1}(k) e^{-ikx} dk is (C_y/C)(a_n - H_n)(x) for |y| < 1 and a_n(x) - H_n(x) for |y| = 1. -/
theorem inversion_isotropic
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (n : ℕ) :
    (∀ k : ℝ, (Real.cosh k : ℂ) * ft (lineModel.XAx (holes l T) (n+2)) k =
      ft (lineModel.a (n+1)) k - ft (holes l T (n+1)) k) ∧
    (Integrable fun k : ℝ => Real.cosh k * ‖ft (lineModel.XAx (holes l T) (n+2)) k‖) ∧
    ∀ x y : ℝ, (|y| < 1 → ((2 * π : ℝ) : ℂ)⁻¹ * ∫ k : ℝ, (Real.cosh (y * k) : ℂ) *
        ft (lineModel.XAx (holes l T) (n+2)) k * cexp (-(k * x * I)) =
        (conv volume (kL 1 y) (fun u => lineModel.a (n+1) u - holes l T (n+1) u) x : ℝ)) ∧
      (|y| = 1 → ((2 * π : ℝ) : ℂ)⁻¹ * ∫ k : ℝ, (Real.cosh (y * k) : ℂ) *
        ft (lineModel.XAx (holes l T) (n+2)) k * cexp (-(k * x * I)) =
        (lineModel.a (n+1) x - holes l T (n+1) x : ℝ)) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' := hl; have hT' := hT
  rw [← hs] at hl' hT'
  have hR : ∀ m, Reg volume (holes l T (m+1)) := fun m => (line_reg hl' hT' (by omega)).1
  have hF : Reg volume fun u => lineModel.a (n+1) u - holes l T (n+1) u := (Heights.row_reg lineModel n).sub (hR n)
  have key : ∀ k : ℝ, (Real.cosh k : ℂ) * ft (lineModel.XAx (holes l T) (n+2)) k =
      ft (lineModel.a (n+1)) k - ft (holes l T (n+1)) k := fun k => by
    have h1 := (Heights.tr_XAx lineHeights hR n k).1
    have h2 : Real.cosh (lineHeights.t * lineChars.τ k) = Real.cosh k := by
      change Real.cosh (1 * |k|) = _
      rw [one_mul, Real.cosh_abs]
    rw [h2] at h1
    exact h1
  have key' : ∀ k : ℝ, (Real.cosh k : ℂ) * ft (lineModel.XAx (holes l T) (n+2)) k =
      ft (fun u => lineModel.a (n+1) u - holes l T (n+1) u) k := fun k => by
    rw [key]; exact (lineChars.tr_sub (Heights.row_reg lineModel n).int (hR n).int k).symm
  have hi : Integrable (ft fun u => lineModel.a (n+1) u - holes l T (n+1) u) := by
    have h1 : Integrable (ft (lineModel.a (n+1))) := by
      have e : lineModel.a (n+1) = aLine (((n+1 : ℕ) : ℝ) * 1) := lineHeights.A_row n
      rw [e]; exact ft_aLine_int (by positivity)
    have h2 := ft_integrable (line_H_si hl' hT' (j := n+1) (by omega))
    refine (h1.sub h2).congr (Eventually.of_forall fun k => ?_)
    exact (lineChars.tr_sub (Heights.row_reg lineModel n).int (hR n).int k).symm
  refine ⟨key, ?_, fun x y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · refine hi.norm.congr (Eventually.of_forall fun k => ?_)
    simp only
    rw [← key' k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos k).le]
  · have hg : Reg volume (conv volume (kL 1 y) fun u => lineModel.a (n+1) u - holes l T (n+1) u) :=
      Reg.conv (integrable_kL one_pos hy) hF
    have e : ∀ k : ℝ, (Real.cosh (y * k) : ℂ) * ft (lineModel.XAx (holes l T) (n+2)) k =
        ft (conv volume (kL 1 y) fun u => lineModel.a (n+1) u - holes l T (n+1) u) k := fun k => by
      have h1 := (Heights.tr_XAx lineHeights hR n k).2 (y := y) hy
      have h2 : Real.cosh (y * lineChars.τ k) = Real.cosh (y * k) := by
        change Real.cosh (y * |k|) = _
        rw [← Real.cosh_abs, abs_mul, abs_abs, ← abs_mul, Real.cosh_abs]
      rw [h2] at h1
      exact h1
    have hj : Integrable (ft (conv volume (kL 1 y) fun u => lineModel.a (n+1) u - holes l T (n+1) u)) := by
      refine hi.norm.mono' (ft_cont hg.int).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
      rw [← e k, ← key' k, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.cosh_pos _).le, Real.norm_of_nonneg (Real.cosh_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.cosh_le_cosh.2 ?_) (norm_nonneg _)
      rw [abs_mul]
      nlinarith [abs_nonneg k]
    rw [← fext_ft hg.ci hj x]
    unfold fext
    simp only [e]
  · rw [← fext_ft hF.ci hi x]
    unfold fext
    have h1 : ∀ k : ℝ, Real.cosh (y * k) = Real.cosh k := fun k => by
      rw [← Real.cosh_abs, abs_mul, hy, one_mul, Real.cosh_abs]
    simp only [h1, key']

end Line

/-! ### The circle -/

section Circle

/-- The coefficients over one period of a function on the line. -/
def per (f : ℝ → ℝ) (k : ℤ) : ℂ := ∫ x in (0:ℝ)..(2 * π), cexp (k * x * I) * f x

theorem circ_tr (F : Circ → ℝ) (k : ℤ) : ∫ u : Circ, ek k u * (F u : ℂ) = per (Smooth.lift F) k := by
  have h := AddCircle.intervalIntegral_preimage (2 * π) 0 (fun x : Circ => ek k x * (F x : ℂ))
  rw [zero_add] at h
  rw [← h]
  unfold per Smooth.lift
  simp only [ek_coe]

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f f' : ℝ → ℝ} {p : ℝ} (hp : Function.Periodic f p) (hd : ∀ x, HasDerivAt f (f' x) x) :
    Function.Periodic f' p := fun x => by
  have h1 : HasDerivAt (fun x => f (x + p)) (f' (x + p)) x := (hd (x + p)).comp_add_const x p
  rw [show (fun x => f (x + p)) = f from funext hp] at h1
  exact h1.unique (hd x)

theorem exp_period (k : ℤ) : cexp (k * ((2 * π : ℝ) : ℂ) * I) = 1 := by
  rw [show (k : ℂ) * ((2 * π : ℝ) : ℂ) * I = k * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Integration by parts over one period. -/
theorem per_deriv {f f' : ℝ → ℝ} (hp : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (k : ℤ) : per f' k = -(k * I) * per f k := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have e : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cexp (k * x * I) * (f x : ℂ))
      (k * I * (cexp (k * x * I) * f x) + cexp (k * x * I) * f' x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => (k : ℂ) * x * I) (k * I) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (k : ℂ)).mul_const I
    refine (h1.cexp.mul (hd x).ofReal_comp).congr_deriv ?_
    ring
  have c1 : Continuous fun x : ℝ => (k : ℂ) * I * (cexp (k * x * I) * f x) := by fun_prop
  have c2 : Continuous fun x : ℝ => cexp (k * x * I) * (f' x : ℂ) := by fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π) (fun x _ => e x)
    ((c1.add c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, exp_period] at h1
  have h2 : f (2 * π) = f 0 := by simpa using hp 0
  rw [h2] at h1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, sub_self] at h1
  unfold per
  linear_combination h1

/-- The coefficients of a periodic function with two bounded derivatives are O(1/k²). -/
theorem per_summable {f f' f'' : ℝ → ℝ} (hp : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) (hc : Continuous f'') {C : ℝ} (hC : ∀ x, |f'' x| ≤ C) : Summable (per f) := by
  have hc' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hd' x).continuousAt
  have h1 : ∀ k : ℤ, ‖per f'' k‖ = (k:ℝ)^2 * ‖per f k‖ := fun k => by
    rw [per_deriv (periodic_deriv hp hd) hd' hc, per_deriv hp hd hc', norm_mul, norm_mul, norm_neg, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_intCast, ← mul_assoc, ← sq, sq_abs]
  have h2 : ∀ k : ℤ, ‖per f'' k‖ ≤ C * (2 * π) := fun k => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := C)
      (f := fun x : ℝ => cexp (k * x * I) * (f'' x : ℂ)) fun x _ => by
        rw [norm_mul, show (k:ℂ) * x * I = ((k * x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
          one_mul, Complex.norm_real]
        exact hC x
    rwa [sub_zero, abs_of_pos Real.two_pi_pos] at h
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => C * (2 * π) * (1 / (k:ℝ)^2))
    ((Real.summable_one_div_int_pow.2 one_lt_two).mul_left _) ?_
  refine (Set.finite_singleton (0:ℤ)).subset fun k hk => ?_
  by_contra h0
  refine hk ?_
  have h3 : 0 < (k:ℝ)^2 := by
    have : (k:ℝ) ≠ 0 := by exact_mod_cast h0
    positivity
  change ‖per f k‖ ≤ C * (2 * π) * (1 / (k:ℝ)^2)
  rw [mul_one_div, le_div_iff₀ h3, mul_comm, ← h1]
  exact h2 k

/-- Fourier inversion on the circle for summable coefficients. -/
theorem circ_inversion {F : Circ → ℝ} (hF : Continuous F) (h : Summable fun k : ℤ => ∫ u : Circ, ek k u * (F u : ℂ))
    (x : Circ) : HasSum (fun k : ℤ => ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ u : Circ, ek k u * (F u : ℂ)) * ek (-k) x)) (F x) := by
  let G : C(Circ, ℂ) := ⟨fun x => (F x : ℂ), Complex.continuous_ofReal.comp hF⟩
  have hT : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h0 : ∀ k : ℤ, fourierCoeff G (-k) = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ u : Circ, ek k u * (F u : ℂ) := fun k => by
    rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le,
      Complex.real_smul, inv_mul_cancel_left₀ hT]
    unfold fourierCoeff
    rw [neg_neg]
    rfl
  have h1 : Summable (fourierCoeff G) := by
    rw [← (Equiv.neg ℤ).summable_iff]
    exact (h.mul_left (((2 * π : ℝ) : ℂ)⁻¹)).congr fun k => (h0 k).symm
  have h2 := has_pointwise_sum_fourier_series_of_summable h1 x
  rw [← (Equiv.neg ℤ).hasSum_iff] at h2
  refine h2.congr_fun fun k => ?_
  change _ = fourierCoeff G (-k) • fourier (-k) x
  rw [h0, smul_eq_mul, mul_assoc]; rfl

/-- Two bounded derivatives of the lift give summable coefficients. -/
theorem circ_summable {F : Circ → ℝ} (h : SB (Smooth.lift F)) : Summable fun k : ℤ => ∫ u : Circ, ek k u * (F u : ℂ) := by
  obtain ⟨-, f', hd, -, f'', hd', hc, C, hC⟩ := h 2
  have hp : Function.Periodic (Smooth.lift F) (2 * π) := fun x => by
    unfold Smooth.lift
    rw [AddCircle.coe_add_period]
  exact (per_summable hp hd hd' hc (C := C) fun x => (hC x).trans_eq (mul_one C)).congr fun k => (circ_tr F k).symm

variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}

theorem SB.of_contDiff {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (hb : ∀ k, ∃ C, ∀ x, |iteratedDeriv k f x| ≤ C) : SB f := by
  have key : ∀ n k, Sm (Dom fun _ => 1) n (iteratedDeriv k f) := by
    intro n
    induction n with
    | zero => exact fun k => dom_one.2 ⟨h.continuous_iteratedDeriv k (by exact_mod_cast le_top), hb k⟩
    | succ n ih =>
      refine fun k => ⟨dom_one.2 ⟨h.continuous_iteratedDeriv k (by exact_mod_cast le_top), hb k⟩,
        iteratedDeriv (k+1) f, fun x => ?_, ih (k+1)⟩
      have h1 := (h.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) x
      rw [iteratedDeriv_succ]
      exact h1.hasDerivAt
  exact fun n => by simpa using key n 0

/-- **(4.14) for Δ > 1 in the Fourier variable**, with t = arcosh Δ.  Let l, T solve (4.2)-(4.4) and H_n = q_n T_n.  Then
cosh(tk) X̂_{n+1}(k) = â_n(k) - Ĥ_n(k) for integer k, these coefficients are absolutely summable, and Fourier inversion holds for
|y| ≤ t: (2π)⁻¹ Σ_k cosh(yk) X̂_{n+1}(k) e^{-ikx} is (C_y/C)(a_n - H_n)(x) for |y| < t and a_n(x) - H_n(x) for |y| = t. -/
theorem inversion_easyAxis
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) (n : ℕ) :
    (∀ k : ℤ, (Real.cosh (Real.arcosh Δ * k) : ℂ) *
        ∫ u : Circ, ek k u * ((circleModel Δ hΔ).XAx (holes l T) (n+2) u : ℂ) =
      (∫ u : Circ, ek k u * ((circleModel Δ hΔ).a (n+1) u : ℂ)) - ∫ u : Circ, ek k u * (holes l T (n+1) u : ℂ)) ∧
    (Summable fun k : ℤ => Real.cosh (Real.arcosh Δ * k) *
        ‖∫ u : Circ, ek k u * ((circleModel Δ hΔ).XAx (holes l T) (n+2) u : ℂ)‖) ∧
    ∀ (x : Circ) (y : ℝ), (|y| < Real.arcosh Δ → HasSum (fun k : ℤ => ((2 * π : ℝ) : ℂ)⁻¹ *
          ((Real.cosh (y * k) : ℂ) * (∫ u : Circ, ek k u * ((circleModel Δ hΔ).XAx (holes l T) (n+2) u : ℂ)) * ek (-k) x))
        (conv volume (kC (Real.arcosh Δ) y) (fun u => (circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u) x : ℝ)) ∧
      (|y| = Real.arcosh Δ → HasSum (fun k : ℤ => ((2 * π : ℝ) : ℂ)⁻¹ *
          ((Real.cosh (y * k) : ℂ) * (∫ u : Circ, ek k u * ((circleModel Δ hΔ).XAx (holes l T) (n+2) u : ℂ)) * ek (-k) x))
        ((circleModel Δ hΔ).a (n+1) x - holes l T (n+1) x : ℝ)) := by
  have ht := Real.arcosh_pos hΔ
  have hc : ∀ m, Continuous (holes l T (m+1)) := circ_holes hΔ hl hT
  have hR : ∀ m, Reg volume (holes l T (m+1)) := fun m => Reg.of_circ (hc m)
  have hFc : Continuous fun u => (circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u :=
    ((circleModel Δ hΔ).a_cont n).sub (hc n)
  have hF := Reg.of_circ hFc
  have hco : ∀ y : ℝ, ∀ k : ℤ, Real.cosh (y * circChars.τ k) = Real.cosh (y * k) := fun y k => by
    change Real.cosh (y * |(k:ℝ)|) = _
    rw [← Real.cosh_abs, abs_mul, abs_abs, ← abs_mul, Real.cosh_abs]
  have key := fun k : ℤ => (Heights.tr_XAx (circHeights Δ hΔ) hR n k).1
  have key' : ∀ k : ℤ, (Real.cosh (Real.arcosh Δ * k) : ℂ) *
        ∫ u : Circ, ek k u * ((circleModel Δ hΔ).XAx (holes l T) (n+2) u : ℂ) =
      ∫ u : Circ, ek k u * (((circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u : ℝ) : ℂ) := fun k => by
    have h1 := key k
    rw [← circChars.tr_sub (Heights.row_reg (circleModel Δ hΔ) n).int (hR n).int k,
      show (circHeights Δ hΔ).t = Real.arcosh Δ from rfl, hco] at h1
    exact h1
  have hS : Summable fun k : ℤ => ∫ u : Circ, ek k u * (((circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u : ℝ) : ℂ) := by
    refine circ_summable (F := fun u => (circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u) ?_
    have h1 : SB (Smooth.lift (holes l T (n+1))) :=
      have h2 := (smooth_easyAxis hΔ hl hT (j := n+1) (by omega)).2.1
      SB.of_contDiff h2.1 h2.2
    have h3 : SB (Smooth.lift ((circleModel Δ hΔ).a (n+1))) := aPer_sb (y := ((n+1 : ℕ):ℝ) * Real.arcosh Δ) (by positivity)
    have e : Smooth.lift (fun u => (circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u) = fun x =>
        Smooth.lift ((circleModel Δ hΔ).a (n+1)) x + (-1) * Smooth.lift (holes l T (n+1)) x := by
      funext x; unfold Smooth.lift; ring
    rw [e]
    exact h3.add (h1.smul (-1))
  refine ⟨fun k => ?_, ?_, fun x y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have h1 := key k
    rw [show (circHeights Δ hΔ).t = Real.arcosh Δ from rfl, hco] at h1
    exact h1
  · refine hS.norm.congr fun k => ?_
    rw [← key' k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  · have hg : Reg volume (conv volume (kC (Real.arcosh Δ) y) fun u => (circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u) :=
      Reg.conv (circ_κ_reg ht hy).int hF
    have e : ∀ k : ℤ, (Real.cosh (y * k) : ℂ) *
        (∫ u : Circ, ek k u * ((circleModel Δ hΔ).XAx (holes l T) (n+2) u : ℂ)) = ∫ u : Circ, ek k u *
          (conv volume (kC (Real.arcosh Δ) y) (fun u => (circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u) u : ℂ) :=
      fun k => by
        have h1 := (Heights.tr_XAx (circHeights Δ hΔ) hR n k).2 (y := y) hy
        rw [hco] at h1
        exact h1
    have hj : Summable fun k : ℤ => ∫ u : Circ, ek k u *
        (conv volume (kC (Real.arcosh Δ) y) (fun u => (circleModel Δ hΔ).a (n+1) u - holes l T (n+1) u) u : ℂ) := by
      refine Summable.of_norm_bounded hS.norm fun k => ?_
      rw [← e k, ← key' k, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.cosh_pos _).le, Real.norm_of_nonneg (Real.cosh_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.cosh_le_cosh.2 ?_) (norm_nonneg _)
      rw [abs_mul, abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)
    refine (circ_inversion hg.cont hj x).congr_fun fun k => ?_
    rw [e k]
  · refine (circ_inversion hFc hS x).congr_fun fun k => ?_
    have h1 : Real.cosh (y * k) = Real.cosh (Real.arcosh Δ * k) := by
      rw [← Real.cosh_abs, abs_mul, hy, ← Real.cosh_abs (Real.arcosh Δ * k), abs_mul, abs_of_pos ht]
    rw [h1, key' k]

end Circle

#print axioms Heights.tr_XAx
#print axioms inversion_isotropic
#print axioms inversion_easyAxis
end XXZ.AnnalsGibbs.TBA.Axis
end
