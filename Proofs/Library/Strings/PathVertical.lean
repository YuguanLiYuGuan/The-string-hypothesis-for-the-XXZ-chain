import StringsIX.PathTable
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Vertical integration of the two elementary logarithms at the
initial point. Division by the value at the observation point allows
the complex logarithm to be taken near one even on a branch cut. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Origin
open AnnalsGibbs.Inversion.Reorder.Fusion Complex Filter
open Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 470000

theorem log_norm {f : ℂ → ℂ} {t : ℝ} {c : ℂ}
    (h : HasDerivAt f c (t:ℂ)) (hn : f t ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log ‖f x‖) (c / f t).re t := by
  have hh := ((h.div_const (f t)).clog (by simp [hn])).real_of_complex
  rw [div_self hn,div_one] at hh
  refine (hh.add_const (Real.log ‖f t‖)).congr_of_eventuallyEq ?_
  have hne := h.comp_ofReal.continuousAt.eventually_ne hn
  filter_upwards [hne] with x hx
  rw [Complex.log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hn),
    sub_add_cancel]

def vertical (v : ℂ) (t : ℝ) := v + (t:ℂ)*I/2
def edge (v : ℂ) (t : ℝ) := Real.log ‖sinh (vertical v t)‖
def growth (v : ℂ) (t : ℝ) := -(cosh (vertical v t) / sinh (vertical v t)).im / 2

theorem bulk {v : ℂ} (hv : v.re ≠ 0) : sinh v ≠ 0 := by
  simpa only [Ends.u,Nat.cast_zero,zero_mul,add_zero] using (Twisted.grid 0).bulk_ne hv 0

theorem vertical_re (v : ℂ) (t : ℝ) : (vertical v t).re = v.re := by simp [vertical]

theorem edge_derivative {v : ℂ} (hv : v.re ≠ 0) (t : ℝ) :
    HasDerivAt (edge v) (growth v t) t := by
  have hn := bulk (show (vertical v t).re ≠ 0 by rwa [vertical_re])
  have hh := log_norm (((((hasDerivAt_id' (t:ℂ)).mul_const I).div_const 2).const_add v).csinh) hn
  have he : cosh (vertical v t) * (1 * I / 2) / sinh (vertical v t) =
      cosh (vertical v t) / sinh (vertical v t) * I / 2 := by ring
  change HasDerivAt (edge v)
    (cosh (vertical v t) * (1 * I / 2) / sinh (vertical v t)).re t at hh
  rw [he] at hh
  simpa only [growth,div_ofNat_re,mul_I_re] using hh

theorem continuous_growth {v : ℂ} (hv : v.re ≠ 0) : Continuous (growth v) := by
  have hn (t : ℝ) : sinh (vertical v t) ≠ 0 := bulk (by rwa [vertical_re])
  have hc : Continuous (vertical v) := by unfold vertical; fun_prop
  have hd := (Complex.continuous_cosh.comp hc).div (Complex.continuous_sinh.comp hc) hn
  exact (Complex.continuous_im.comp hd).neg.div_const _

theorem integral_growth {v : ℂ} (hv : v.re ≠ 0) (y : ℝ) :
    (∫ t in (0:ℝ)..y, growth v t) = edge v y - edge v 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => edge_derivative hv t)
    ((continuous_growth hv).intervalIntegrable 0 y)

theorem midline {v w : ℂ} {b : Bool} (hr : w.re = v.re) (hi : w.im+v.im = phase b) :
    edge w 0 = edge v 0 := by
  simp only [edge,vertical,ofReal_zero,zero_mul,zero_div,add_zero]
  rw [← edgeHeight_sinh,← edgeHeight_sinh,edgeHeight,edgeHeight,cos_angle,cos_angle,hr]
  have hh : Real.cos (2*w.im) = Real.cos (2*v.im) := by
    rw [show 2*w.im = 2*phase b-2*v.im by linarith,Real.cos_sub]
    cases b <;> simp [phase]
  rw [hh]

#print axioms XXZ.StringsIX.Segment.Plane.Origin.edge_derivative
#print axioms XXZ.StringsIX.Segment.Plane.Origin.integral_growth
#print axioms XXZ.StringsIX.Segment.Plane.Origin.midline
end XXZ.StringsIX.Segment.Plane.Origin
end
