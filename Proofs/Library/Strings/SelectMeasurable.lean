import StringsIX.SelectSource
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Joint measurability in the source and observation variables of the
three normalized scalar kernels, with the endpoint values included. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000


def JointlyMeasurable (K : ℂ → Point → ℝ) : Prop :=
  Measurable (fun t : Point × ℂ => K t.2 t.1)

theorem JointlyMeasurable.of_charts {K : ℂ → Point → ℝ}
    (hf : Measurable (fun t : ℂ × ℂ => K t.2 (Sum.inl t.1)))
    (hi : Measurable (fun t : ℂ => K t infinity)) :
    JointlyMeasurable K := by
  refine (MeasurableEquiv.sumProdDistrib ℂ Unit ℂ).symm.measurable_comp_iff.mp ?_
  exact measurable_fun_sum hf (hi.comp measurable_snd)

theorem JointlyMeasurable.translated {K : ℂ → Point → ℝ} (h : JointlyMeasurable K) (a : ℂ) :
    Measurable (Function.uncurry fun (z : OnePoint ℂ) (w : ℂ) => K (w+a) (chart z)) := by
  unfold JointlyMeasurable at h
  exact h.comp ((measurable_chart.comp measurable_fst).prodMk (measurable_snd.add measurable_const))

theorem projected_measurable {P : ℂ → ℂ} (hP : Measurable P) :
    JointlyMeasurable (projectedKernel P) := by
  apply JointlyMeasurable.of_charts
  · change Measurable (fun t : ℂ × ℂ => if t.1 = 0 then (P t.2).re / 2
        else kernel (P t.2) (Complex.log t.1))
    refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ ?_
    · fun_prop
    unfold kernel source
    fun_prop
  · change Measurable (fun w : ℂ => -((P w).re / 2))
    fun_prop

theorem plane_measurable : JointlyMeasurable planeKernel := by
  apply JointlyMeasurable.of_charts
  · change Measurable (fun t : ℂ × ℂ => rootKernel plane planeSource t.2 t.1)
    unfold rootKernel plane planeSource
    fun_prop
  exact measurable_const

theorem hyperbolic_measurable : JointlyMeasurable (projectedKernel id) :=
  projected_measurable measurable_id

theorem sine_measurable : JointlyMeasurable (projectedKernel unwind) :=
  projected_measurable (by unfold unwind; fun_prop)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.JointlyMeasurable.translated
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.projected_measurable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.plane_measurable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_measurable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sine_measurable
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
