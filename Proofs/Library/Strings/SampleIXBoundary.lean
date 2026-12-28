import StringsIX.ReturnIXSite
import StringsIX.BoundaryPhysical
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Hold the anisotropy and spectral point fixed. Differentiate the actual
multiplier in the real boundary parameter b. For the periodic model the
convention Q.twist b = exp(-ib) gives the factor +is. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open Set Filter Complex
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable (c : Model)

/-- The complex extension here is in the boundary field. The argument
of Model.boundaryRatio, used earlier, varies the anisotropy instead. -/
def fieldMultiplier (z : ℂ) : ℂ :=
  if c.per then (-1:ℂ)^(c.p*c.L) * exp ((c.s:ℂ)*I*z)
  else productAt c.t c.d c.s (c.w/2) id z / productAt c.t c.d c.s (c.w/2) Neg.neg z

theorem fieldMultiplier_real (x : ℝ) :
    c.fieldMultiplier x = ({c with b := x} : Model).m := by
  simp only [fieldMultiplier,m]
  split
  · rw [Q.twist,← exp_nat_mul,neg_mul,mul_neg,← mul_assoc,exp_neg,div_inv_eq_mul]
  rw [Ends.r,Finset.prod_div_distrib]
  rfl

theorem fieldMultiplier_analytic (x : ℝ) : AnalyticAt ℂ c.fieldMultiplier (x:ℂ) := by
  unfold fieldMultiplier
  by_cases h : c.per
  · simp only [ite_eq_left h]
    exact analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id))
  simp only [ite_eq_right h]
  refine (productAt_analytic c.t c.d c.s (c.w/2) id x).div
    (productAt_analytic c.t c.d c.s (c.w/2) Neg.neg x) ?_
  have hv : (c.w/2).re ≠ 0 := by rw [← c.x0]; exact c.x0_off
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (Ends.mk c.t x c.d).reflected_ne hv i)

theorem m_b_differentiable :
    DifferentiableAt ℝ (fun x : ℝ => ({c with b := x} : Model).m) c.b := by
  simp_rw [← c.fieldMultiplier_real]
  exact (c.fieldMultiplier_analytic c.b).differentiableAt.hasDerivAt.comp_ofReal.differentiableAt

theorem m_b_twist (h : c.per) :
    HasDerivAt (fun x : ℝ => ({c with b := x} : Model).m) ((c.s:ℂ)*I*c.m) c.b := by
  have he : c.fieldMultiplier c.b = c.m := c.fieldMultiplier_real _
  rw [← he]
  simp_rw [← c.fieldMultiplier_real]
  simp only [fieldMultiplier,ite_eq_left h]
  have hd := ((((hasDerivAt_id' (c.b:ℂ)).const_mul ((c.s:ℂ)*I)).cexp).const_mul
    ((-1:ℂ)^(c.p*c.L))).comp_ofReal
  rw [mul_one] at hd
  simpa only [mul_left_comm,mul_comm,mul_assoc] using hd

theorem m_b_twist_norm (h : c.per) (hm : c.m = 1) :
    ‖deriv (fun x : ℝ => ({c with b := x} : Model).m) c.b‖ = (c.s:ℝ) := by
  rw [(c.m_b_twist h).deriv,hm,mul_one,norm_mul,norm_I,mul_one,norm_natCast]

theorem field_angle : Terminal.angle c.p c.s = I*(c.t:ℂ) := by
  have hs : (c.s:ℝ) ≠ 0 := by exact_mod_cast c.hs.ne'
  have he : Real.pi * ((c.p:ℝ)/c.s) = c.t := by
    rw [← mul_div_assoc,div_eq_iff hs,mul_comm Real.pi,mul_comm c.t]
    exact c.hp.symm
  rw [Boundary.angle_I,he]

theorem m_b_open (h : ¬c.per) (x : ℝ) :
    ({c with b := x} : Model).m = Boundary.physical c.p c.s c.w c.d x := by
  rw [Boundary.physical_eq,c.field_angle]
  simp only [m,ite_eq_right h]
  rfl

theorem m_b_deriv_ne (hp : c.p.Coprime c.s) (hm : c.m = 1) :
    deriv (fun x : ℝ => ({c with b := x} : Model).m) c.b ≠ 0 := by
  by_cases h : c.per
  · refine norm_ne_zero_iff.mp ?_
    rw [c.m_b_twist_norm h hm]
    exact_mod_cast c.hs.ne'
  have hm' : Boundary.physical c.p c.s c.w c.d c.b = 1 := by
    rw [← c.m_b_open h]
    exact hm
  obtain ⟨z,hz,hne⟩ := Boundary.physical_deriv c.two_le hp c.hw c.b c.d hm'
  rw [show (fun x : ℝ => ({c with b := x} : Model).m) =
      (fun x : ℝ => Boundary.physical c.p c.s c.w c.d x) from funext (c.m_b_open h),
    hz.comp_ofReal.deriv]
  exact hne

/-- A prescribed spectral point suffices even without the coprime
assumption. In the open case use perturb_field at that very point. -/
theorem m_b_eventually :
    ∀ᶠ x : ℝ in 𝓝[≠] c.b, ({c with b := x} : Model).m ≠ 1 := by
  by_cases h : c.per
  · simp only [m,ite_eq_left h]
    filter_upwards [perturb_twist c.hs c.p c.L c.b] with x hx
    exact fun e => hx (((div_eq_one_iff_eq (pow_ne_zero _ (exp_ne_zero _))).mp e).symm)
  have hv : (c.w/2).re ≠ 0 := by rw [← c.x0]; exact c.x0_off
  simp only [m,ite_eq_right h]
  exact perturb_field c.hn hv c.hs c.b c.d

#print axioms XXZ.StringsIX.Resonance.Model.fieldMultiplier_real
#print axioms XXZ.StringsIX.Resonance.Model.fieldMultiplier_analytic
#print axioms XXZ.StringsIX.Resonance.Model.m_b_differentiable
#print axioms XXZ.StringsIX.Resonance.Model.m_b_twist
#print axioms XXZ.StringsIX.Resonance.Model.m_b_twist_norm
#print axioms XXZ.StringsIX.Resonance.Model.field_angle
#print axioms XXZ.StringsIX.Resonance.Model.m_b_open
#print axioms XXZ.StringsIX.Resonance.Model.m_b_deriv_ne
#print axioms XXZ.StringsIX.Resonance.Model.m_b_eventually
end XXZ.StringsIX.Resonance.Model
end
