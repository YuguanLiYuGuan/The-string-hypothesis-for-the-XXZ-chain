import StringsIX.SelectInfinity
import StringsIX.SelectSource

/-! Joint scalar continuity at the two ends in the topology of
the sphere, with both source and observation allowed to vary. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000


open Complex
def atInfinity (z : OnePoint ℂ) := z.elim 0 Inv.inv

theorem reciprocal_continuous : ContinuousAt atInfinity OnePoint.infty := by
  rw [OnePoint.continuousAt_infty',coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

theorem reciprocal_chart :
    ∀ᶠ z in 𝓝 (OnePoint.infty : OnePoint ℂ), chart z = reciprocal (atInfinity z) := by
  filter_upwards [eventually_ne_nhds (OnePoint.infty_ne_coe (0:ℂ))] with z hz
  induction z using OnePoint.rec with
  | infty => simp [chart,reciprocal,atInfinity]
  | coe x =>
    have hx : x ≠ 0 := fun h => hz (congrArg OnePoint.some h)
    simp [chart,atInfinity,reciprocal,inv_ne_zero hx]

def RegularAt (K : ℂ → Point → ℝ) (z : OnePoint ℂ) : Prop :=
  ∀ w : ℂ, ContinuousAt (fun q : OnePoint ℂ × ℂ => K q.2 (chart q.1)) (z,w)

theorem regular_plane : RegularAt planeKernel OnePoint.infty := by
  intro w
  let x := (OnePoint.infty (X:=ℂ),w)
  have hi : ContinuousAt (fun q : OnePoint ℂ × ℂ => atInfinity q.1) x :=
    reciprocal_continuous.comp (x := x) (f := Prod.fst) continuous_fst.continuousAt
  have he := (continuous_snd.continuousAt.mul hi).sub (continuousAt_const (y:=(1:ℂ)))
  have hn : x.2 * atInfinity x.1 - 1 ≠ 0 := by simp [x,atInfinity]
  have ha := hi.norm.add (continuousAt_const (y:=(1:ℝ)))
  have hc := (he.norm.log (norm_ne_zero_iff.mpr hn)).sub (ha.log (by simp [x,atInfinity]))
  apply hc.congr_of_eventuallyEq
  filter_upwards [he.eventually_ne hn,(continuous_fst.tendsto x).eventually
    reciprocal_chart] with q hq hh
  rw [hh]
  exact plane_formula _ _ hq

theorem regular_infinity {P : ℂ → ℂ} (h : Continuous P) :
    RegularAt (projectedKernel P) OnePoint.infty := by
  intro w
  let x := (OnePoint.infty (X:=ℂ),w)
  have hi : ContinuousAt (fun q : OnePoint ℂ × ℂ => atInfinity q.1) x :=
    reciprocal_continuous.comp (x := x) (f := Prod.fst) continuous_fst.continuousAt
  have hv : ContinuousAt (fun q : OnePoint ℂ × ℂ => P q.2) x := (h.comp continuous_snd).continuousAt
  have he := (hv.cexp.mul hi).sub (continuousAt_const (y:=(1:ℂ)))
  have hn : exp (P x.2) * atInfinity x.1 - 1 ≠ 0 := by simp [x,atInfinity]
  have hc := (he.norm.log (norm_ne_zero_iff.mpr hn)).sub ((Complex.continuous_re.continuousAt.comp hv).div_const 2)
  apply hc.congr_of_eventuallyEq
  filter_upwards [he.eventually_ne hn,(continuous_fst.tendsto x).eventually
    reciprocal_chart,hi.tendsto.eventually small_source] with q hq hh hs
  rw [hh]
  exact positive_formula _ _ _ hs hq

theorem regular_origin {P : ℂ → ℂ} (h : Continuous P) :
    RegularAt (projectedKernel P) ((0:ℂ) : OnePoint ℂ) := by
  intro w
  have e : Topology.IsOpenEmbedding
      (Prod.map ((↑) : ℂ → OnePoint ℂ) (id : ℂ → ℂ)) :=
    OnePoint.isOpenEmbedding_coe.prodMap Topology.IsOpenEmbedding.id
  apply (e.continuousAt_iff (x := (0,w))).mp
  change ContinuousAt (fun q : ℂ × ℂ => projectedKernel P q.2 (Sum.inl q.1)) (0,w)
  have hv : ContinuousAt (fun q : ℂ × ℂ => P q.2) (0,w) := (h.comp continuous_snd).continuousAt
  have he := hv.cexp.sub continuous_fst.continuousAt
  have hn : exp (P w) - 0 ≠ 0 := by rw [sub_zero]; exact exp_ne_zero _
  have hc := (he.norm.log (norm_ne_zero_iff.mpr hn)).sub ((Complex.continuous_re.continuousAt.comp hv).div_const 2)
  apply hc.congr_of_eventuallyEq
  filter_upwards [he.eventually_ne hn,(continuous_fst.tendsto ((0:ℂ),w)).eventually small_source]
    with q hq hs
  exact negative_formula _ _ _ hs hq

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.reciprocal_continuous
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.reciprocal_chart
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.regular_plane
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.regular_infinity
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.regular_origin
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
