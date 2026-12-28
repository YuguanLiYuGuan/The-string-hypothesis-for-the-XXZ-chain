import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Step 65 orbit §2, the degree restriction. Use Cauchy–Pompeiu
on each annulus against a single Laurent monomial. The logarithmic
coordinate calculation follows Mathlib.Analysis.Complex.CauchyIntegral,
circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable,
retaining the area term. See checks/P4Det/BETTER_PROOFS.md. -/
noncomputable section
open Complex MeasureTheory Filter Set
open scoped Real Topology Interval
namespace XXZ.Step65.Orbits.Annulus

def mean (g : ℂ → ℂ) (x : ℝ) :=
  (1/(2*π) : ℝ) • ∫ t in (0:ℝ)..2*π, g (x+t*I)

def area (g : ℂ → ℂ) (w : ℂ) :=
  I • fderiv ℝ g w 1 - fderiv ℝ g w I

variable {g : ℂ → ℂ} {a b : ℝ}

theorem mean_norm {C : ℝ} (h : ∀ t : ℝ, ‖g (a+t*I)‖ ≤ C) : ‖mean g a‖ ≤ C := by
  rw [mean,norm_smul,Real.norm_of_nonneg (by positivity),one_div,inv_mul_le_iff₀ Real.two_pi_pos]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => h t)).trans
  rw [sub_zero,abs_of_pos Real.two_pi_pos,mul_comm]

theorem mean_difference (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2*π*I))
    (a b : ℝ) :
    I • (mean g b - mean g a) = (1/(2*π) : ℝ) • ∫ x in a..b,
      ∫ t in (0:ℝ)..2*π, area g (x+t*I) := by
  have hc : Continuous (area g) := by
    have hf : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
    unfold area
    fun_prop
  have h := integral_boundary_rect_of_differentiableOn_real g ⟨a,0⟩ ⟨b,2*π⟩
    (hg.differentiable one_ne_zero).differentiableOn
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc))
  have ht (x : ℝ) : g (x + ((2*π:ℝ):ℂ)*I) = g x := by
    push_cast
    exact hp x
  simp only [ofReal_zero,zero_mul,add_zero,ht,sub_self,zero_add,←smul_sub] at h
  rw [mean,mean,←smul_sub,smul_comm]
  exact congrArg ((1/(2*π) : ℝ) • ·) h

theorem mean_sub_norm (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2*π*I))
    (hab : a ≤ b) {B : ℝ → ℝ} (hb : Continuous B)
    (h : ∀ x ∈ Ioc a b, ∀ t : ℝ, ‖area g (x+t*I)‖ ≤ B x) :
    ‖mean g b - mean g a‖ ≤ ∫ x in a..b, B x := by
  rw [←one_mul ‖_‖,←norm_I,←norm_smul,mean_difference hg hp,norm_smul,
    Real.norm_of_nonneg (by positivity),one_div,inv_mul_le_iff₀ Real.two_pi_pos,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ ((continuous_const.mul hb).intervalIntegrable _ _)
  refine Eventually.of_forall fun x hx => ?_
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => h x hx t)).trans
  rw [sub_zero,abs_of_pos Real.two_pi_pos,mul_comm,Pi.mul_apply]

theorem inner_bound (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2*π*I))
    {C H : ℝ} (hc : 0 ≤ C)
    (h : ∀ x : ℝ, x ≤ 0 → ∀ t : ℝ, ‖area g (x+t*I)‖ ≤ C*Real.exp x)
    (hb : ∀ x : ℝ, x ≤ 0 → ∀ t : ℝ, ‖g (x+t*I)‖ ≤ H*Real.exp x) :
    ‖mean g 0‖ ≤ C := by
  have ht : Tendsto (fun x => C + H * Real.exp x) atBot (𝓝 C) := by
    simpa using (Real.tendsto_exp_atBot.const_mul H).const_add C
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [eventually_le_atBot (0:ℝ)] with a ha
  have hd := mean_sub_norm hg hp ha (B:=fun x => C * Real.exp x)
    (by fun_prop) fun x hx => h x hx.2
  rw [intervalIntegral.integral_const_mul,integral_exp,Real.exp_zero] at hd
  exact (norm_le_norm_sub_add (mean g 0) (mean g a)).trans
    (add_le_add (hd.trans (mul_le_of_le_one_right hc (sub_le_self _ (Real.exp_pos _).le)))
      (mean_norm (hb a ha)))

theorem outer_bound (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2*π*I))
    {C H q : ℝ} (hc : 0 ≤ C) (hq : 0 < q)
    (h : ∀ x : ℝ, 0 ≤ x → ∀ t : ℝ, ‖area g (x+t*I)‖ ≤ C*Real.exp (-q*x))
    (hb : ∀ x : ℝ, 0 ≤ x → ∀ t : ℝ, ‖g (x+t*I)‖ ≤ H*Real.exp (-q*x)) :
    ‖mean g 0‖ ≤ C/q := by
  have ht : Tendsto (fun x => C/q + H * Real.exp (-q*x)) atTop (𝓝 (C/q)) := by
    have hm : Tendsto (fun x => Real.exp (-q*x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hq))
    simpa using (hm.const_mul H).const_add (C/q)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  have hd := mean_sub_norm hg hp ha (B:=fun x => C * Real.exp (-q*x))
    (by fun_prop) fun x hx => h x hx.1.le
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left Real.exp
    (neg_ne_zero.mpr hq.ne'),mul_zero,integral_exp,Real.exp_zero,smul_eq_mul,
    show C * ((-q)⁻¹ * (Real.exp (-q*a) - 1)) = C/q * (1-Real.exp (-q*a)) by
      field_simp;ring] at hd
  rw [norm_sub_rev] at hd
  exact (norm_le_norm_sub_add (mean g 0) (mean g a)).trans
    (add_le_add (hd.trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (Real.exp_pos _).le))) (mean_norm (hb a ha)))

end XXZ.Step65.Orbits.Annulus
