import StringsIX.OppIXPrimitiveAny
import StringsIX.OppIXPrimitiveCut
import StringsIX.OppIXPrimitiveOdd

/-! Gradients of the actual rate on the cylinder in the closest-edge
coordinate. Differentiation is performed after pullback to the plane.
The real and imaginary axes keep the normalization of the manuscript. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Spin.MetricForm Spin.MetricForm.Line
open Reorder Reorder.Fusion Reorder.Fusion.Selection WithLp Q.Generic
open Resonance.Model Resonance.Opp.General

open XXZ.StringsIX.SplitIX InnerProductSpace
open scoped ComplexConjugate


open Segment.Plane
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

variable {T : Type} {M : ℕ} {phaseBit : Bool} {t δ : ℝ} {w : ℂ} {p : Segment.Plane.Point}
variable {c : Model} {d : Schedule T} {f : T → ℝ} {r : T} {b z : ℝ}

def cylindrical (w : ℂ) : Segment.Plane.Point := (w.re,w.im)
def localRate (c : Model) (d : Schedule T) (f : T → ℝ) (r : T) (w : ℂ) :=
  physicalRate c.t d f c.s r (cylindrical w)

theorem rate_eq_correction (hs : c.strip) (hw : coordinate w ∈ band (Real.pi/c.s))
    (d : Schedule T) (f : T → ℝ) (r : T) :
    localRate c d f r w = correction hs (d.coupling r) (f r) w := by
  have ha : w.re ≠ 0 ∧ |w.im - Real.pi| < Real.pi/c.s := by
    simpa [coordinate,band,sub_eq_add_neg] using hw
  have h' : (c.onStrip w ha.1).strip := ⟨hs.1,ha.2⟩
  exact terminal_rate (p := cylindrical w) h' rfl rfl d f r

theorem rate_near (hs : c.strip) (d : Schedule T) (f : T → ℝ) (r : T) :
    localRate c d f r =ᶠ[𝓝 c.w] correction hs (d.coupling r) (f r) := by
  have hc : Continuous coordinate := by unfold coordinate; fun_prop
  filter_upwards [hc.continuousAt.eventually
    ((band_open _).eventually_mem (coordinate_inside hs))] with v hv
  exact rate_eq_correction hs hv d f r

theorem rate_direction (hs : c.strip)
    (hu : uniformBulk (d.coupling r) (f r) (Real.cos c.t)) :
    Direction (localRate c d f r) (-hs.meanOpp (d.coupling r) (f r)) c.w :=
  (correction_direction hs (model_data hs hu)).congr (rate_near hs d f r).symm

theorem rate_gradients (hs : c.strip)
    (hu : uniformBulk (d.coupling r) (f r) (Real.cos c.t)) :
    Odd.grad (localRate c d f r) c.w = -hs.meanOpp (d.coupling r) (f r) ∧
    Odd.grad (fun v => physicalHeight v + localRate c d f r v) c.w =
      c.jSite - hs.meanOpp (d.coupling r) (f r) := by
  have hh := rate_direction (d := d) (r := r) (f := f) hs hu
  rw [sub_eq_add_neg]
  exact ⟨hh.gradient,((height_direction c).add hh).gradient⟩

theorem rate_normal (hs : c.strip)
    (hu : uniformBulk (d.coupling r) (f r) (Real.cos c.t)) :
    HasDerivAt (fun y : ℝ => localRate c d f r (c.w+y*I))
      (hs.meanOpp (d.coupling r) (f r)).im 0 := by
  simpa only [neg_im,neg_neg] using
    (rate_direction (d := d) (r := r) (f := f) hs hu).vertical

theorem anti_coordinate (hs : c.strip) (hd : Data (Real.pi/c.s) (field hs b z)) :
    HasDerivAt (anti (field hs b z) ∘ coordinate) (-hs.meanOpp b z) c.w ∧
    (fun w => (anti (field hs b z) (coordinate w)).re) =ᶠ[𝓝 c.w] correction hs b z := by
  have hc : HasDerivAt coordinate 1 c.w := (hasDerivAt_id' c.w).add_const _
  constructor
  · simpa only [mul_one,field_eq] using (hd.primitive (coordinate_inside hs)).1.comp c.w hc
  filter_upwards [hc.continuousAt.eventually
    ((band_open _).eventually_mem (coordinate_inside hs))] with v hv
  exact (hd.primitive hv).2.trans (correction_eq hs b z v).symm

theorem rate_harmonic (hs : c.strip)
    (hu : uniformBulk (d.coupling r) (f r) (Real.cos c.t)) :
    HarmonicAt (localRate c d f r) c.w := by
  have hd := model_data hs hu
  have ha : DifferentiableOn ℂ (anti (field hs (d.coupling r) (f r))) (band (Real.pi/c.s)) :=
    fun _ hv => (hd.primitive hv).1.differentiableAt.differentiableWithinAt
  have hc : AnalyticAt ℂ coordinate c.w := by unfold coordinate; fun_prop
  have h := ((ha.analyticOnNhd (band_open _) _ (coordinate_inside hs)).comp hc).harmonicAt_re
  exact (harmonicAt_congr_nhds
    ((anti_coordinate hs hd).2.trans (rate_near hs d f r).symm)).mp h

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_eq_correction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_near
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_gradients
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_normal
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.anti_coordinate
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.rate_harmonic
end XXZ.StringsIX.Resonance.Opp.Primitive
end
