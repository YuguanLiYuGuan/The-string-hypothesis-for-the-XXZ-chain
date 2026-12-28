import XXZ.PhaseFourDetOrbitAnnulus

/-! Step 65 orbit §2. Each Laurent coefficient outside [0,a) is
small, with an explicit loss 1/q in the exterior estimate. The
argument includes a = 0. -/
noncomputable section
open Complex MeasureTheory Filter Set
open scoped Real Topology
namespace XXZ.Step65.Orbits.Annulus

def wave (j : ℤ) (z : ℂ) := exp (((-j:ℤ):ℂ)*z)

def mode (g : ℂ → ℂ) (j : ℤ) := mean (wave j * g) 0

theorem wave_periodic (j : ℤ) : Function.Periodic (wave j) (2*π*I) := by
  intro z
  rw [wave,mul_add,exp_add,exp_int_mul_two_pi_mul_I,mul_one,wave]

theorem wave_norm (j : ℤ) (x t : ℝ) :
    ‖wave j (x+t*I)‖ = Real.exp (-(j:ℝ)*x) := by
  rw [wave,norm_exp]
  congr 1
  simp [mul_re,mul_im]

theorem area_wave (j : ℤ) {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (z : ℂ) :
    area (wave j * g) z = wave j z * area g z := by
  have h : DifferentiableAt ℂ (wave j) z := by unfold wave;fun_prop
  have hm := (h.hasFDerivAt.restrictScalars ℝ).mul ((hg.differentiable one_ne_zero) z).hasFDerivAt
  have hi : fderiv ℂ (wave j) z I = I * fderiv ℂ (wave j) z 1 := by
    simp
  unfold area
  rw [hm.fderiv]
  have ht (u : ℂ) : (fderiv ℂ (wave j) z).restrictScalars ℝ u = fderiv ℂ (wave j) z u := rfl
  simp only [add_apply,smul_apply,ht,smul_eq_mul,hi]
  ring

structure Bounds (a : ℕ) (q C H : ℝ) (g : ℂ → ℂ) : Prop where
  regular : ContDiff ℝ 1 g
  period : Function.Periodic g (2*π*I)
  pos : 0 < q
  le_one : q ≤ 1
  error : 0 ≤ C
  growth : 0 ≤ H
  small : ∀ x : ℝ, x ≤ 0 → ∀ t : ℝ, ‖g (x+t*I)‖ ≤ H ∧ ‖area g (x+t*I)‖ ≤ C
  large : ∀ x : ℝ, 0 ≤ x → ∀ t : ℝ,
    ‖g (x+t*I)‖ ≤ H*Real.exp ((a-q)*x) ∧ ‖area g (x+t*I)‖ ≤ C*Real.exp ((a-q)*x)

variable {a : ℕ} {q C H : ℝ} {g : ℂ → ℂ} {j : ℤ}

theorem Bounds.low (h : Bounds a q C H g) (hj : j < 0) : ‖mode g j‖ ≤ C := by
  have hl (x : ℝ) (hx : x ≤ 0) : Real.exp (-(j:ℝ)*x) ≤ Real.exp x := by
    have hh : (1:ℝ) ≤ -(j:ℝ) := by exact_mod_cast (show 1 ≤ -j by omega)
    exact Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonpos_right hh hx)
  have hw : ContDiff ℝ 1 (wave j) := by unfold wave;fun_prop
  apply inner_bound (g:=wave j * g) (H:=H) (hw.mul h.regular) ((wave_periodic j).mul h.period) h.error
  · intro x hx t
    rw [area_wave j h.regular,norm_mul,wave_norm,mul_comm]
    exact mul_le_mul (h.small x hx t).2 (hl x hx) (by positivity) h.error
  intro x hx t
  rw [Pi.mul_apply,norm_mul,wave_norm,mul_comm]
  exact mul_le_mul (h.small x hx t).1 (hl x hx) (by positivity) h.growth

theorem Bounds.high (h : Bounds a q C H g) (hj : (a:ℤ) ≤ j) : ‖mode g j‖ ≤ C/q := by
  have hl (x : ℝ) (hx : 0 ≤ x) :
      Real.exp ((a-q)*x) * Real.exp (-(j:ℝ)*x) ≤ Real.exp (-q*x) := by
    have hh : (a:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hh hx]
  have hw : ContDiff ℝ 1 (wave j) := by unfold wave;fun_prop
  apply outer_bound (g:=wave j * g) (H:=H) (hw.mul h.regular) ((wave_periodic j).mul h.period) h.error h.pos
  · intro x hx t
    rw [area_wave j h.regular,norm_mul,wave_norm,mul_comm]
    apply (mul_le_mul_of_nonneg_right (h.large x hx t).2 (by positivity :
      0 ≤ Real.exp (-(j:ℝ)*x))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl x hx) h.error
  intro x hx t
  rw [Pi.mul_apply,norm_mul,wave_norm,mul_comm]
  apply (mul_le_mul_of_nonneg_right (h.large x hx t).1 (by positivity :
    0 ≤ Real.exp (-(j:ℝ)*x))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl x hx) h.growth

open Polynomial
local instance instTwoPiPos : Fact (0 < 2 * π) := Fact.mk Real.two_pi_pos

def tracePoly (p : ℂ[X]) (z : ℂ) := p.eval (exp z)

theorem mode_tracePoly (p : ℂ[X]) (j : ℤ) :
    mode (tracePoly p) j = if 0 ≤ j then p.coeff j.natAbs else 0 := by
  rw [←p.fourierCoeff_toAddCircle j,fourierCoeff_eq_intervalIntegral _ _ 0,mode,mean,zero_add]
  apply congrArg ((1/(2*π) : ℝ) • ·)
  apply intervalIntegral.integral_congr
  intro t _
  have ht : @fourier (2*π) (-j) t = wave j (t*I) := by
    rw [fourier_coe_apply,wave]
    push_cast
    congr 1
    have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hu : (AddCircle.toCircle (t : AddCircle (2*π)) : ℂ) = exp (t*I) := by
    have hh := fourier_coe_apply (n:=1) (T:=2*π) (x:=t)
    rw [fourier_apply,one_smul] at hh
    rw [hh]
    push_cast
    congr 1
    have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hv : p.toAddCircle t = p.eval (exp (t*I)) := by
    rw [←hu]
    simp [Polynomial.toAddCircle]
  dsimp only
  rw [ht,hv,Pi.mul_apply,ofReal_zero,zero_add,smul_eq_mul]
  rfl

def trunc (a : ℕ) (g : ℂ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range a, Polynomial.C (mode g k) * X^k

theorem coeff_trunc (a : ℕ) (g : ℂ → ℂ) (k : ℕ) :
    (trunc a g).coeff k = if k < a then mode g k else 0 := by
  simp [trunc,coeff_C_mul,coeff_X_pow]

theorem degree_trunc (a : ℕ) (g : ℂ → ℂ) : (trunc a g).degree < a := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_trunc,ite_eq_right (not_lt.mpr hk)]

end XXZ.Step65.Orbits.Annulus
