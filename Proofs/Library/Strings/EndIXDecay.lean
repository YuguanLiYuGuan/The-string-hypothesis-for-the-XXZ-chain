import StringsIX.EndIXInterp

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Pass
namespace Charge
open Matrix
theorem scale_perturbation (m : ℕ) (r : ℝ) :
    let V := fun y : ℂ => perturbation (d:=m+1) Q.rational y
    factorX m r • V r = ((1-(r:ℂ))*factorX m 0) • V 0 + ((r:ℂ)*factorX m 1) • V 1 := by
  intro V
  ext x u
  have he := congrArg (fun X : Block => Matrix.trace (X*sectionK Q.rational 0 x.2.2 u.2.2))
    (scale_dot m x.2.1 u.2.1 x.1 u.1 r)
  simp only [Matrix.smul_mul,add_mul,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul] at he
  simp only [V,perturbation,Matrix.smul_apply,Matrix.of_apply,Matrix.add_apply,smul_eq_mul]
  linear_combination (norm := ring) 2*Q.rational.s Q.rational.η * he

theorem scaling_at_infty (m : ℕ) :
    Tendsto (fun r : ℝ => ((r:ℂ)⁻¹)^2 * factorX m r) atTop (𝓝 (1/4)) := by
  have he : Tendsto (fun r : ℝ => (r:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_zero,ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hs := tendsto_const_nhds (x:=(1:ℂ)/4) |>.add
    ((he.pow 2).mul_const ((((m:ℂ)+1)/2)^2))
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hp := ofReal_ne_zero.mpr hr.ne'
  rw [factorX,linear_factor]
  field_simp
  ring

theorem rational_decay (m : ℕ) :
    Tendsto (fun r : ℝ => perturbation (d:=m+1) Q.rational r) atTop (𝓝 0) := by
  let V := fun y : ℂ => perturbation (d:=m+1) Q.rational y
  have hi : Tendsto (fun r : ℝ => (r:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_zero,ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have ha := ((hi.pow 2).sub hi).mul_const (factorX m 0)
  have hb := hi.mul_const (factorX m 1)
  have h := (scaling_at_infty m).inv₀ (by norm_num)
  have hs := h.smul ((ha.smul (tendsto_const_nhds (x:=V 0))).add
    (hb.smul (tendsto_const_nhds (x:=V 1))))
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,zero_mul,zero_smul,zero_add,smul_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hr' := ofReal_ne_zero.mpr hr.ne'
  have hg := good_real r m
  have hn : factorX m r ≠ 0 := mul_ne_zero hg.1 hg.2
  have hh : ((r:ℂ)⁻¹)^2 * factorX m r ≠ 0 := by positivity
  change _ = V r
  apply (inv_smul_eq_iff₀ hh).mpr
  have h₁ : (r:ℂ)⁻¹^2 * ((1-(r:ℂ))*factorX m 0) =
      ((r:ℂ)⁻¹^2 - (r:ℂ)⁻¹)*factorX m 0 := by field_simp
  have h₂ : (r:ℂ)⁻¹^2 * ((r:ℂ)*factorX m 1) = (r:ℂ)⁻¹*factorX m 1 := by field_simp
  rw [mul_smul ((r:ℂ)⁻¹^2) (factorX m r),scale_perturbation m r,smul_add,
    smul_smul,smul_smul,h₁,h₂]

#print axioms scale_perturbation
#print axioms scaling_at_infty
#print axioms rational_decay
end Charge
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
