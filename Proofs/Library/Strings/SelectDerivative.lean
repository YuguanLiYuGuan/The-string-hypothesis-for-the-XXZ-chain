import StringsIX.SelectMeasurable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Directional derivatives of the scalar kernels in the observation
variable away from their poles. The values assigned at poles are
irrelevant for Lᵖ classes. Directions 1 and I give the two components. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000


open Complex

def differential (P : ℂ → ℂ) (v w : ℂ) : Point → ℝ
  | Sum.inl z => (exp (P w) * P v / (exp (P w) - z)).re - (P v).re / 2
  | Sum.inr _ => -((P v).re / 2)

def planeDifferential (v w : ℂ) : Point → ℝ
  | Sum.inl z => (v / (w-z)).re
  | Sum.inr _ => 0

theorem real_along {f : ℂ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun t : ℝ => (f t).re) d.re 0 :=
  HasDerivAt.real_of_complex (z:=(0:ℝ)) (by simpa only [ofReal_zero] using h)

theorem log_along {f : ℂ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) (hn : f 0 ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖f t‖) (d / f 0).re 0 := by
  have hg := (h.div_const (f 0)).clog (by simp [div_self hn])
  rw [div_self hn,div_one] at hg
  have hc := (real_along hg).add_const (Real.log ‖f 0‖)
  apply hc.congr_of_eventuallyEq
  have ht : ContinuousAt (fun t : ℝ => f t) 0 :=
    (show ContinuousAt f ((0:ℝ):ℂ) by simpa using h.continuousAt).comp
      (x:=(0:ℝ)) (f:=fun x : ℝ => (x:ℂ)) continuous_ofReal.continuousAt
  filter_upwards [ht.eventually_ne (by simpa using hn)] with t ht'
  change Real.log ‖f t‖ = (log (f t / f 0)).re + Real.log ‖f 0‖
  rw [log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr ht') (norm_ne_zero_iff.mpr hn),
    sub_add_cancel]

theorem plane_derivative (v w : ℂ) (z : Point) (hz : z ≠ Sum.inl w) :
    HasDerivAt (fun t : ℝ => planeKernel (w+(t:ℂ)*v) z) (planeDifferential v w z) 0 := by
  rcases z with z|⟨⟩
  · have h : w-z ≠ 0 := sub_ne_zero.mpr (fun he => hz (congrArg Sum.inl he.symm))
    have hd := ((((hasDerivAt_id' (0:ℂ)).mul_const v).const_add w).sub_const z).div_const 2
    have ha := (log_along hd (by simpa using h)).sub_const (planeSource z)
    simpa only [planeKernel,rootKernel,plane,planeDifferential,one_mul,zero_mul,
      add_zero,div_div_div_cancel_right₀ (show (2:ℂ) ≠ 0 from two_ne_zero)] using ha
  exact hasDerivAt_const _ _

theorem cylinder_derivative {P : ℂ → ℂ} (hp : ∀ a b t, P (a+t*b) = P a + t*P b)
    (v w : ℂ) (z : Point) (hz : z ≠ project P w) :
    HasDerivAt (fun t : ℝ => projectedKernel P (w+(t:ℂ)*v) z) (differential P v w z) 0 := by
  have hd : HasDerivAt (fun t : ℂ => P (w+t*v)) (P v) 0 := by
    simp_rw [hp]
    simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (P v)).const_add (P w))
  have hr := (real_along hd).div_const 2
  rcases z with z|⟨⟩
  · have h : exp (P w) - z ≠ 0 := sub_ne_zero.mpr (fun he => hz (congrArg Sum.inl he.symm))
    by_cases h0 : z = 0
    · subst z
      simpa [projectedKernel,differential,mul_div_cancel_left₀ _ (exp_ne_zero _),
        show (P v).re - (P v).re/2 = (P v).re/2 by ring] using hr
    have hl := log_along (hd.cexp.sub_const z) (by simpa using h)
    simp only [zero_mul,add_zero] at hl
    have hv := (hl.sub hr).sub_const (Real.log 2 + (log z).re/2 + source (log z))
    apply hv.congr_of_eventuallyEq
    have ht : ContinuousAt (fun t : ℝ => exp (P (w+(t:ℂ)*v))-z) 0 := by
      simp_rw [hp]
      fun_prop
    filter_upwards [ht.eventually_ne (by simpa using h)] with t ht'
    have he := log_difference (P (w+(t:ℂ)*v)) (log z) (by rw [exp_log h0]; exact ht')
    rw [exp_log h0] at he
    change projectedKernel P _ (Sum.inl z) = Real.log ‖exp (P (w+(t:ℂ)*v))-z‖ -
      (P (w+(t:ℂ)*v)).re/2 - _
    rw [projectedKernel,ite_eq_right h0,he]
    ring
  exact hr.neg

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.log_along
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.plane_derivative
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.cylinder_derivative
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
