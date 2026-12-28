import StringsIX.AbsIXSides
import StringsIX.OppIXPrimitiveRate

/-! Continuity and real directional derivatives of the explicit
comparison function follow from the two primitives. No odd identity
is used for these assertions. For identifying its gradient, it will
suffice to know the odd identity almost everywhere. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000


open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

variable {W : ℝ → ℝ}

theorem site_continuous (c : Model) : ContinuousAt physicalHeight c.w := by
  have h : Continuous (fun u : ℂ => ‖sinh (u/2)‖) := by fun_prop
  exact h.continuousAt.log (norm_ne_zero_iff.mpr c.bulk_ne)

theorem correction_continuous (hs : c.strip)
    (hd : Data (Real.pi/c.s) (field hs b z)) :
    ContinuousAt (correction hs b z) c.w := by
  obtain ⟨ha,he⟩ := anti_coordinate hs hd
  exact (continuous_re.continuousAt.comp ha.continuousAt).congr he

theorem odd_continuous (hs : c.strip) (hw : Integrable W) :
    ContinuousAt (fun u => Odd.potential ((c.s:ℝ)/2) W (Primitive.coordinate u)) c.w := by
  let r := (c.s:ℝ)/2
  have hc : Continuous Primitive.coordinate := by unfold Primitive.coordinate; fun_prop
  have hh : (r:ℂ)*Primitive.coordinate c.w ∈ Odd.strip := by
    simpa only [r,Primitive.coordinate,sub_eq_add_neg] using primitive_strip hs
  have ha := (Odd.analytic_deriv hw hh).continuousAt.comp hc.continuousAt
  have hb : Continuous (fun u => (r:ℂ)*Primitive.coordinate u) := continuous_const.mul hc
  have he : (fun u => (Odd.analyticPrim r W (Primitive.coordinate u)).re / 2) =ᶠ[𝓝 c.w]
      (fun u => Odd.potential r W (Primitive.coordinate u)) := by
    filter_upwards [hb.continuousAt.eventually (Odd.strip_open.eventually_mem hh)] with v hv
    exact (Odd.potential_eq hw hv).symm
  exact ((continuous_re.continuousAt.comp ha).div_const 2).congr he

theorem minus_continuous (hs : c.strip)
    (hd : Data (Real.pi/c.s) (field hs b z)) (hw : Integrable W) :
    ContinuousAt (minusPotential hs b z W) c.w :=
  (((site_continuous c).add (correction_continuous hs hd)).div_const 2).sub
    (odd_continuous hs hw)

theorem minus_regular (hs : c.strip)
    (hd : Data (Real.pi/c.s) (field hs b z)) (hw : Integrable W) :
    Direction (minusPotential hs b z W) (Odd.grad (minusPotential hs b z W) c.w) c.w := by
  have h := (potential_direction hs hd).half.sub (odd_direction hs hw)
  have he : Odd.grad (minusPotential hs b z W) c.w =
      (c.jSite - hs.meanOpp b z)/2 - Odd.value ((c.s:ℝ)/2) W (c.w-Real.pi*I)/2 :=
    h.gradient
  rw [he]
  exact h

theorem smooth_compare (hs : c.strip) (hd : Data (Real.pi/c.s) (field hs b z))
    (hw : Integrable W) :
    ContinuousOn (minusPotential hs b z W) (central c.s) ∧
    ∀ w ∈ central c.s, Direction (minusPotential hs b z W)
      (Odd.grad (minusPotential hs b z W) w) w := by
  constructor
  · intro u hu
    have h : (c.onStrip u hu.1).strip := ⟨hs.1,hu.2⟩
    exact (minus_continuous (b := b) (z := z) h hd hw).continuousWithinAt
  intro u hu
  have h : (c.onStrip u hu.1).strip := ⟨hs.1,hu.2⟩
  exact minus_regular (b := b) (z := z) h hd hw

def OddAE (c : Model) (b z : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ᵐ w : ℂ ∂volume, ∀ h : w ∈ central c.s,
    let d := c.onStrip w h.1
    d.mu false b z (Real.cos c.t) - d.mu true b z (Real.cos c.t) =
      Odd.value ((c.s:ℝ)/2) W (w-Real.pi*I)

theorem odd_ae (h : OddIdentity c b z W) : OddAE c b z W := Eventually.of_forall h
theorem odd_ae_zero (c : Model) (b : ℝ) : OddAE c b 0 (fun _ => 0) :=
  odd_ae (odd_identity_zero c b)

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.site_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.correction_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.odd_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.minus_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.minus_regular
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.smooth_compare
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.odd_ae
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.odd_ae_zero
end XXZ.StringsIX.Resonance.Opp.Absolute
end
