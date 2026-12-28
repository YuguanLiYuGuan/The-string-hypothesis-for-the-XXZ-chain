import StringsIX.SelectCharts

/-! In the rational case use the reciprocal coordinate at infinity.
The normalized kernel tends to zero for each finite observation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

theorem plane_formula (w z : ℂ) (he : w*z - 1 ≠ 0) :
    planeKernel w (reciprocal z) = Real.log ‖w*z - 1‖ - Real.log (‖z‖+1) := by
  by_cases h : z = 0
  · subst z
    simp [reciprocal,infinity,planeKernel]
  have hmul : w - z⁻¹ = (w*z-1) * z⁻¹ := by rw [sub_mul,mul_assoc,mul_inv_cancel₀ h,mul_one,one_mul]
  have hnorm := norm_ne_zero_iff.mpr (inv_ne_zero h)
  have hpos : 1 + ‖z⁻¹‖ = (‖z‖+1) * ‖z⁻¹‖ := by
    rw [add_mul,one_mul,norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hr : ‖z‖+1 ≠ 0 := by positivity
  rw [reciprocal,ite_eq_right h,planeKernel,rootKernel,plane,planeSource,hmul,hpos,
    norm_div,Complex.norm_two,norm_mul,
    Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr he) hnorm) two_ne_zero,
    Real.log_div (mul_ne_zero hr hnorm) two_ne_zero,
    Real.log_mul (norm_ne_zero_iff.mpr he) hnorm,Real.log_mul hr hnorm]
  ring

theorem continuous_plane (w : ℂ) : ContinuousAt (fun z => planeKernel w (reciprocal z)) 0 := by
  have he : ContinuousAt (fun z => w*z - 1) 0 :=
    (continuousAt_const.mul continuousAt_id).sub continuousAt_const
  have hn : w*0 - 1 ≠ 0 := by simp
  have ha : ContinuousAt (fun z : ℂ => ‖z‖+1) 0 := continuousAt_id.norm.add continuousAt_const
  have hc := (he.norm.log (norm_ne_zero_iff.mpr hn)).sub (ha.log (by simp))
  apply hc.congr_of_eventuallyEq
  filter_upwards [he.eventually_ne hn] with z hz
  exact plane_formula w z hz

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.plane_formula
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.continuous_plane
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
