import StringsIX.AbsIXProject
import StringsIX.CoreIXActualAnalytic
import StringsIX.OppIXPrimitiveOdd

/-! The return difference already has a holomorphic primitive separately
on the two connected components. Consequently an absolute formula is
available without assuming the integral representation of the odd part. -/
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

def returns (c : Model) (b z : ℝ) (u : ℂ) :=
  let d := c.returnModel (Primitive.shift Real.pi u)
  d.mu false b z (Real.cos c.t) - d.mu true b z (Real.cos c.t)

theorem returns_on (c : Model) (b z : ℝ) (hw : w ∈ central c.s) :
    returns c b z (Primitive.coordinate w) =
      (c.onStrip w hw.1).mu false b z (Real.cos c.t) -
      (c.onStrip w hw.1).mu true b z (Real.cos c.t) := by
  have he : Primitive.shift Real.pi (Primitive.coordinate w) = w := by simp [Primitive.shift,Primitive.coordinate]
  unfold returns
  rw [he,c.returnModel_eq hw.1]

theorem returns_diff (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t)) :
    DifferentiableOn ℂ (returns c b z) (band (Real.pi/c.s)) := by
  have hf := (mu_holomorphic hs.1 hu false).differentiableOn
  have hg := (mu_holomorphic hs.1 hu true).differentiableOn
  have hd : Differentiable ℂ (Primitive.shift Real.pi) := fun u =>
    ((hasDerivAt_id' u).add_const _).differentiableAt
  exact (hf.sub hg).comp hd.differentiableOn fun _ h => to_central.mpr h

def returnPrim (c : Model) (b z : ℝ) (w : ℂ) :=
  -anti (returns c b z) (Primitive.coordinate w)

def returnHeight (c : Model) (b z : ℝ) (w : ℂ) := (returnPrim c b z w).re / 2

theorem returnPrim_deriv (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t))
    (hw : w ∈ central c.s) :
    HasDerivAt (returnPrim c b z) (returns c b z (Primitive.coordinate w)) w := by
  have hc : HasDerivAt Primitive.coordinate 1 w := (hasDerivAt_id' w).add_const _
  have hd := anti_deriv (returns_diff hs hu) (from_central hw)
  simpa only [neg_neg,mul_one] using! hd.neg.comp w hc

theorem returnPrim_analytic (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t)) :
    AnalyticOnNhd ℂ (returnPrim c b z) (central c.s) := by
  have hd : DifferentiableOn ℂ (returnPrim c b z) (central c.s) :=
    fun _ hw => (returnPrim_deriv hs hu hw).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd c.returnRegion_open

theorem returnHeight_direction (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t))
    (hw : w ∈ central c.s) :
    Direction (returnHeight c b z) (returns c b z (Primitive.coordinate w) / 2) w := by
  have hd : Direction (fun v => (returnPrim c b z v).re)
      (returns c b z (Primitive.coordinate w)) w :=
    real_direction (returnPrim_deriv hs hu hw) (Eventually.of_forall fun _ => rfl)
  exact hd.half


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.returns_on
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.returns_diff
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.returnPrim_deriv
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.returnPrim_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.returnHeight_direction
end XXZ.StringsIX.Resonance.Opp.Absolute
end
