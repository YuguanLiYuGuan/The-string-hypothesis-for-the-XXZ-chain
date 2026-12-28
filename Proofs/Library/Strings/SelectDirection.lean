import StringsIX.SelectDerivative
import StringsIX.SelectEndpoint

/-! The directional derivative kernels in the two standard charts.
At a cylinder end the derivative of the missing linear term survives. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000


open Complex

theorem differential_project {P : ℂ → ℂ} (h : ∀ w u, P (w-u) = P w - P u) (v w u : ℂ) :
    differential P v w (project P u) =
      (exp (P (w-u)) * P v / (exp (P (w-u))-1)).re - (P v).re / 2 := by
  rw [project,differential,h,exp_sub,
      div_mul_eq_mul_div,div_sub_one (exp_ne_zero _),
      div_div_div_cancel_right₀ (exp_ne_zero _)]

theorem differential_chart (P : ℂ → ℂ) (v w t : ℂ) :
    differential P v w (reciprocal t) =
      (exp (P w) * P v * t / (exp (P w)*t-1)).re - (P v).re / 2 := by
  by_cases ht : t = 0
  · simp [ht,reciprocal,infinity,differential]
  rw [reciprocal,ite_eq_right ht,differential,← inv_mul_cancel₀ ht,← sub_mul,
    mul_div_mul_right _ _ ht]

theorem planeDifferential_chart (v w t : ℂ) :
    planeDifferential v w (reciprocal t) = (v*t / (w*t-1)).re := by
  by_cases ht : t = 0
  · simp [ht,reciprocal,infinity,planeDifferential]
  rw [reciprocal,ite_eq_right ht,planeDifferential,← inv_mul_cancel₀ ht,← sub_mul,
    mul_div_mul_right _ _ ht]

theorem differential_measurable {P : ℂ → ℂ} (hP : Continuous P) (v : ℂ) :
    JointlyMeasurable (differential P v) := by
  apply JointlyMeasurable.of_charts
  · change Measurable (fun t : ℂ × ℂ =>
      (exp (P t.2) * P v / (exp (P t.2) - t.1)).re - (P v).re / 2)
    have hm := hP.measurable
    fun_prop
  exact measurable_const

theorem planeDifferential_measurable (v : ℂ) : JointlyMeasurable (planeDifferential v) := by
  apply JointlyMeasurable.of_charts
  · change Measurable (fun t : ℂ × ℂ => (v/(t.2-t.1)).re)
    fun_prop
  exact measurable_const

theorem differential_infinity {P : ℂ → ℂ} (hP : Continuous P) (v : ℂ) :
    RegularAt (differential P v) OnePoint.infty := by
  intro w
  let x := (OnePoint.infty (X:=ℂ),w)
  have hi : ContinuousAt (fun q : OnePoint ℂ × ℂ => atInfinity q.1) x :=
    reciprocal_continuous.comp (x := x) (f := Prod.fst) continuous_fst.continuousAt
  have hv : ContinuousAt (fun q : OnePoint ℂ × ℂ => exp (P q.2)) x :=
    (hP.comp continuous_snd).continuousAt.cexp
  have hc := ((hv.mul (continuousAt_const (y := P v))).mul hi).div
    ((hv.mul hi).sub (continuousAt_const (y:=(1:ℂ)))) (by simp [atInfinity,x])
  apply ((Complex.continuous_re.continuousAt.comp hc).sub
    (continuousAt_const (y := (P v).re/2))).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto x).eventually reciprocal_chart] with q hh
  rw [hh]
  exact differential_chart _ _ _ _

theorem planeDifferential_infinity (v : ℂ) : RegularAt (planeDifferential v) OnePoint.infty := by
  intro w
  let x := (OnePoint.infty (X:=ℂ),w)
  have hi : ContinuousAt (fun q : OnePoint ℂ × ℂ => atInfinity q.1) x :=
    reciprocal_continuous.comp (x := x) (f := Prod.fst) continuous_fst.continuousAt
  have hc := ((continuousAt_const (y := v)).mul hi).div
    ((continuous_snd.continuousAt.mul hi).sub (continuousAt_const (y:=(1:ℂ)))) (by simp [atInfinity,x])
  apply (Complex.continuous_re.continuousAt.comp hc).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto x).eventually reciprocal_chart] with q hh
  rw [hh]
  exact planeDifferential_chart _ _ _

theorem differential_origin {P : ℂ → ℂ} (hP : Continuous P) (v : ℂ) :
    RegularAt (differential P v) ((0:ℂ) : OnePoint ℂ) := by
  intro w
  have e : Topology.IsOpenEmbedding
      (Prod.map ((↑) : ℂ → OnePoint ℂ) (id : ℂ → ℂ)) :=
    OnePoint.isOpenEmbedding_coe.prodMap Topology.IsOpenEmbedding.id
  apply (e.continuousAt_iff (x := (0,w))).mp
  change ContinuousAt (fun q : ℂ × ℂ =>
    (exp (P q.2) * P v / (exp (P q.2) - q.1)).re - (P v).re/2) (0,w)
  have hv : ContinuousAt (fun q : ℂ × ℂ => exp (P q.2)) (0,w) :=
    (hP.comp continuous_snd).continuousAt.cexp
  have hh := (hv.mul (continuousAt_const (y := P v))).div
    (hv.sub continuous_fst.continuousAt) (by simp)
  exact (Complex.continuous_re.continuousAt.comp hh).sub continuousAt_const

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.differential_project
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.differential_chart
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.planeDifferential_chart
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.differential_measurable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.planeDifferential_measurable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.differential_infinity
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.planeDifferential_infinity
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.differential_origin
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
