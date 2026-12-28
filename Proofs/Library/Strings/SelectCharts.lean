import StringsIX.SelectProjection

/-! Check both assigned endpoint values against continuous limits in
the usual affine and reciprocal coordinates. All statements here are
for a fixed observation w with the source tending to an end. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

def reciprocal (z : ℂ) : Point := if z = 0 then infinity else Sum.inl z⁻¹

theorem negative_formula (p : ℂ → ℂ) (w z : ℂ)
    (hz : ‖z‖ ≤ 1) (he : exp (p w) - z ≠ 0) :
    projectedKernel p w (Sum.inl z) = Real.log ‖exp (p w) - z‖ - (p w).re/2 := by
  by_cases h : z = 0
  · subst z
    rw [← show origin = Sum.inl (0:ℂ) from rfl,project_zero,sub_zero,norm_exp,Real.log_exp]
    ring
  rw [projectedKernel,ite_eq_right h]
  have hh := log_difference (p w) (log z) (by rw [exp_log h]; exact he)
  rw [exp_log h,source,log_re,abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hz)] at hh
  linear_combination -hh

theorem positive_formula (p : ℂ → ℂ) (w z : ℂ)
    (hz : ‖z‖ ≤ 1) (he : exp (p w)*z - 1 ≠ 0) :
    projectedKernel p w (reciprocal z) = Real.log ‖exp (p w)*z - 1‖ - (p w).re/2 := by
  by_cases h : z = 0
  · subst z
    simp [reciprocal,project_infinity]
  let u := log z⁻¹
  have hu : 0 ≤ u.re := by
    rw [show u = log z⁻¹ from rfl,log_re,norm_inv,Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz)
  have hmul : exp (p w) - exp u = (exp (p w)*z-1) * exp u := by
    rw [show u = log z⁻¹ from rfl,exp_log (inv_ne_zero h),sub_mul,mul_assoc,
      mul_inv_cancel₀ h,mul_one,one_mul]
  have hh := log_difference (p w) u (by rw [hmul]; exact mul_ne_zero he (exp_ne_zero _))
  rw [hmul,log_mul_norm he (exp_ne_zero _),norm_exp,Real.log_exp,source,abs_of_nonneg hu] at hh
  rw [reciprocal,ite_eq_right h,projectedKernel,ite_eq_right (inv_ne_zero h)]
  change kernel (p w) u = _
  linear_combination -hh

theorem small_source : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ 1 := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  exact (by simpa using (Metric.mem_ball.mp hz).le : ‖z‖ ≤ 1)

theorem continuous_negative (p : ℂ → ℂ) (w : ℂ) :
    ContinuousAt (fun z => projectedKernel p w (Sum.inl z)) 0 := by
  have he : ContinuousAt (fun z => exp (p w) - z) 0 := continuousAt_const.sub continuousAt_id
  have hn : exp (p w) - 0 ≠ 0 := by rw [sub_zero]; exact exp_ne_zero _
  have hc := (he.norm.log (norm_ne_zero_iff.mpr hn)).sub (continuousAt_const (y:=(p w).re/2))
  apply hc.congr_of_eventuallyEq
  filter_upwards [small_source,he.eventually_ne hn] with z hz h
  exact negative_formula p w z hz h

theorem continuous_positive (p : ℂ → ℂ) (w : ℂ) :
    ContinuousAt (fun z => projectedKernel p w (reciprocal z)) 0 := by
  have he : ContinuousAt (fun z => exp (p w)*z - 1) 0 :=
    (continuousAt_const.mul continuousAt_id).sub continuousAt_const
  have hn : exp (p w)*0 - 1 ≠ 0 := by simp
  have hc := (he.norm.log (norm_ne_zero_iff.mpr hn)).sub (continuousAt_const (y:=(p w).re/2))
  apply hc.congr_of_eventuallyEq
  filter_upwards [small_source,he.eventually_ne hn] with z hz h
  exact positive_formula p w z hz h

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.negative_formula
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.positive_formula
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.continuous_negative
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.continuous_positive
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
