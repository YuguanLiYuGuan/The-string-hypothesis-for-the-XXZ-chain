import StringsIX.SelectSingular
import StringsIX.SelectZeros
import StringsIX.SelectWhole
import StringsIX.SelectSection

/-! The actual kernels of the hyperbolic, trigonometric and rational
chains define continuous local Lᵖ classes for 1 ≤ p < 2. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open Complex Metric
open scoped ENNReal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}

omit [Fact (1 ≤ p)] in
theorem SimpleZeros.log_mem {f : ℂ → ℂ} (h : SimpleZeros f) (hf : Continuous f)
    (hp : 0 < p) (hq : p < 2) (R : ℝ) :
    MemLp (fun z => Real.log ‖f z‖) p (window R) :=
  local_of_bound hp hq hf.norm.measurable.log (h.log_bound hf) R

theorem hyperbolic_lp (hq : p < 2) : ContinuousKernel p (projectedKernel id) := by
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hk := hyperbolic_simple.log_mem (by unfold hyperbolic; fun_prop) hp hq
  have hc : Continuous source := by unfold source; fun_prop
  exact projected_continuity (hq.trans (by simp)).ne hk hc id id continuous_id continuous_id
    (fun _ => rfl) (project_eval id)

theorem sine_lp (hq : p < 2) : ContinuousKernel p (projectedKernel unwind) := by
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hk := circular_simple.log_mem (by unfold circular; fun_prop) hp hq
  have hc : Continuous sineSource := by unfold sineSource; fun_prop
  exact projected_continuity (hq.trans (by simp)).ne hk hc unwind (fun z => z*I)
    (by unfold unwind; fun_prop) (by fun_prop) unwind_mul project_sine

theorem rational_lp (hq : p < 2) : ContinuousKernel p planeKernel := by
  have hp := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  exact plane_continuity (hq.trans (by simp)).ne
    (plane_simple.log_mem (by unfold plane; fun_prop) hp hq)

theorem ContinuousKernel.limit {K : ℂ → Point → ℝ} (h : ContinuousKernel p K)
    (hk : JointlyMeasurable K) {μ : ℕ → Measure Point} (hm : ∀ n, IsFiniteMeasure (μ n))
    {ν : FiniteMeasure (OnePoint ℂ)}
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν))
    {u : ℕ → ℂ} {a : ℂ} (hu : Tendsto u atTop (𝓝 a)) (R : ℝ) :
    Tendsto (fun n => eLpNorm
      ((fun w => ∫ x, K (w+u n) x ∂μ n) -
       (fun w => limitPotential ν K (w+a))) p (window R)) atTop (𝓝 0) := by
  obtain ⟨F,hF,hc⟩ := h R
  exact potential_limit hm hw hu hk hF hc

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SimpleZeros.log_mem
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_lp
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sine_lp
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rational_lp
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ContinuousKernel.limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
