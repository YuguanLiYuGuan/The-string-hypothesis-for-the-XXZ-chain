import StringsIX.VertActual
import StringsIX.VertFiniteDeriv
import StringsIX.OppIXMidSamples

/-! The logarithmic derivative at the first vertex is a weak directional
derivative of the actual empirical potential, including the two ends. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}


open MeasureTheory Selection Selection.Joint
open scoped ENNReal
namespace Frames
local notation "Root" => XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Point
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
variable (G : Frames per t a g) (d : Schedule T) (r₀ r : T)

theorem q_analytic (y : Sigma Index) (w : ℂ) : AnalyticAt ℂ (G.qSample y) w :=
  polynomial_analytic per t a g (G.F _ _) (G.Q _ _) _ _

theorem field_eq (y : Sigma Index) (w : ℂ) :
    node (G.chain d r₀) r w y =
      deriv (G.qSample y) (w + displacement t 0) / G.qSample y (w + displacement t 0) /
        ((passes per:ℂ)*y.1) := by
  have he : (fun z : ℂ => (G.chain d r₀).q r y (z/2) 0) =
      fun z : ℂ => G.qSample y (z+displacement t 0) := by
    funext z
    rw [G.first_vertex]
    simp [qSample,displacement,sub_eq_add_neg]
  unfold node
  rw [he,deriv_comp_add_const,show (G.chain d r₀).q r y (w/2) 0 = _ from congrFun he w,
    Family.scale,plane_scale]
  push_cast
  rfl

theorem node_measurable (y : Sigma Index) :
    Measurable (fun x : Cylinder => node (G.chain d r₀) r (2 * coord x) y) := by
  have hc : Continuous (G.qSample y) := continuous_iff_continuousAt.mpr
    fun z => (G.q_analytic y z).continuousAt
  have ht : Continuous (deriv (G.qSample y)) := continuous_iff_continuousAt.mpr
    fun z => (G.q_analytic y z).deriv.continuousAt
  have hm : Measurable (fun x : Cylinder => 2 * coord x + displacement t 0) :=
    (measurable_const.mul spectral_measurable).add measurable_const
  simp only [field_eq]
  exact ((ht.measurable.comp hm).div (hc.measurable.comp hm)).div measurable_const

theorem node_integral {y : Sigma Index} {m : Measure Root}
    (h : Empirical per y.1 y.2.1 m)
    (hp : PotentialIdentity y.1 y.2.1 (passes per) (G.qSample y) (projectedKernel id) m)
    (v : ℂ) :
    ∀ᵐ p ∂horizontal.prod angular,
      (∫ z, differential id v (2*coord p + displacement t 0) z ∂m) =
        (node (G.chain d r₀) r (2*coord p) y * v).re := by
  have he := (complex_measure horizontal_ac angular).ae (h.direction (displacement t 0) v)
  filter_upwards [he,G.plane_regular d r₀] with p hx hn
  have hq : G.qSample y (2*coord p+displacement t 0) ≠ 0 := by
    rw [← G.plane_samples d r₀ r]
    simpa [Family.Q,Segment.Plane.initial] using hn r y 0 0
  rw [field_eq]
  exact hp.logarithmic hq (G.q_analytic y _).differentiableAt hx

#print axioms field_eq
#print axioms node_measurable
#print axioms node_integral
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end
