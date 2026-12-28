import StringsIX.AbsIXTest
import StringsIX.AbsIXTerminal
import StringsIX.AbsIXReturns

/-! Convert the strict-segment difference on the actual weak limit
into the central-strip equation. Neither terminal node equations
nor an odd-density identity are used for this step. -/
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

variable {per : Bool} {a g ν : ℝ} {G : Frames per c.t a g}
  {d : Schedule Route.Interval} {B : Sigma Index → Prop} {u : ℕ → Sigma Index}
  {m : ℕ → Measure Root}
local notation "Lst" => Route.last

def Sample (G : Frames per t a g) (d : Schedule Route.Interval)
    (ν z : ℝ) (B : Sigma Index → Prop) (u : ℕ → Sigma Index)
    (m : ℕ → Measure Root) (ρ : FiniteMeasure (OnePoint ℂ)) :=
  G.Extracted d Lst (physicalRate t d (Route.field z)) ν General.horizontal General.angular B u m ρ

theorem field_final (z : ℝ) : Route.field z Lst = z := by
  norm_num [Route.field,Route.last]

theorem rate_last (hs : c.strip) (hd : d.coupling Lst = b) (z : ℝ)
    (hw : w ∈ central c.s) :
    Segment.Plane.normalized (physicalRate c.t d (Route.field z)) c.s Lst (cylindrical w) =
      correction hs b z w := by
  have hs' : c.s ≠ 1 := by have := c.two_le; omega
  rw [Segment.Plane.normalized,ite_eq_right hs']
  have he := rate_eq_correction hs (from_central hw) d (Route.field z) Lst
  rw [hd,field_final] at he
  exact he

def Gap (hs : c.strip) (b z : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) :=
  ∀ᵐ w : ℂ ∂volume, w ∈ central c.s →
    V ρ (w-I*c.t) - V ρ (w+I*c.t) = correction hs b z w

theorem extracted_gap (hs : c.strip) (hd : d.coupling Lst = b)
    (e : Sample G d ν z B u m ρ) : Gap hs b z ρ := by
  have hg : ∀ᵐ x : Cylinder ∂volume, ∀ D, Segment.Plane.test c.t D x →
      Family.gapAt ρ (Frames.displacement c.t) D x =
        Segment.Plane.normalized (physicalRate c.t d (Route.field z)) D Lst x :=
    same_area.ae_le (Frames.Extracted.gap e)
  filter_upwards [lift_ae c.hs hg] with w hh hw
  have he := hh hw c.s (full_test c.hs hs.1 c.hp hw)
  rw [gap_eq c.hp,rate_last hs hd z hw] at he
  exact he


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.field_final
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.rate_last
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.extracted_gap
end XXZ.StringsIX.Resonance.Opp.Absolute
end

/-! Absolute potentials at all real fields without any odd-density input.
The correction from the returns is a primitive with one independent
choice of real additive constant on each component. -/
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

def offset (t : ℝ) (k : Bool) : ℂ := if k then I*t else -(I*t)

def bulkPotential (hs : c.strip) (b z : ℝ) (k : Bool) (w : ℂ) :=
  (if k then physicalHeight w - correction hs b z w
    else physicalHeight w + correction hs b z w)/2 - returnHeight c b z w

theorem explicit_difference (hs : c.strip) (b z : ℝ) (w : ℂ) :
    bulkPotential hs b z false w - bulkPotential hs b z true w = correction hs b z w := by
  simp only [bulkPotential,Bool.false_eq_true,↓reduceIte]
  ring

theorem explicit_continuous (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t)) :
    ContinuousOn (bulkPotential hs b z false) (central c.s) := by
  intro v hv
  have h : (c.onStrip v hv.1).strip := ⟨hs.1,hv.2⟩
  have hf : ContinuousAt physicalHeight v := site_continuous (c.onStrip v hv.1)
  have hg : ContinuousAt (correction hs b z) v :=
    correction_continuous (b:=b) (z:=z) h (model_data hs hu)
  have hr : ContinuousAt (returnHeight c b z) v :=
    (continuous_re.continuousAt.comp (returnPrim_deriv hs hu hv).continuousAt).div_const 2
  exact (((hf.add hg).div_const 2).sub hr).continuousWithinAt

theorem explicit_direction (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t))
    (hw : w ∈ central c.s) :
    Direction (bulkPotential hs b z false) (atEdge hs b z w hw) w := by
  let d := c.onStrip w hw.1
  have h : d.strip := ⟨hs.1,hw.2⟩
  have hp : Direction (Primitive.potential hs b z) (d.jSite - h.meanOpp b z) w :=
    potential_direction (b:=b) (z:=z) h (model_data hs hu)
  have he : atEdge hs b z w hw =
      (d.jSite - h.meanOpp b z)/2 - returns c b z (Primitive.coordinate w)/2 := by
    change d.terminalMean b z (d.jSite - h.meanOpp b z) = _
    rw [terminalMean,returns_on c b z hw]
    change (d.jSite - h.meanOpp b z + d.mu true b z (Real.cos c.t) -
      d.mu false b z (Real.cos c.t))/2 = _
    unfold d
    ring
  rw [he]
  exact hp.half.sub (returnHeight_direction hs hu hw)

def FieldPair (hs : c.strip) (b z : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) :=
  ∃ C : Bool → ℝ, ∀ᵐ w : ℂ ∂volume, w ∈ central c.s → ∀ k,
    V ρ (w + offset c.t k) = bulkPotential hs b z k w + C (decide (0 < w.re))

theorem field_pair {hs : c.strip} (h : Node hs b z ρ) (he : Gap hs b z ρ)
    (hu : uniformBulk b z (Real.cos c.t)) : FieldPair hs b z ρ := by
  have hd (v : ℂ) (hv : v ∈ central c.s) :
      Odd.grad (bulkPotential hs b z false) v = atEdge hs b z v hv :=
    (explicit_direction hs hu hv).gradient
  have hf := two_constants (explicit_continuous hs hu) (lifted_weak c.t ρ 1)
    (lifted_weak c.t ρ I) (fun v hv => by rw [hd v hv]; exact explicit_direction hs hu hv)
  have hg : ∀ᵐ w : ℂ ∂volume, w ∈ central c.s →
      gradV ρ c.t 1 w = (Odd.grad (bulkPotential hs b z false) w).re ∧
      gradV ρ c.t I w = -(Odd.grad (bulkPotential hs b z false) w).im := by
    filter_upwards [terminal_derivatives h] with v hv hw
    rw [hd v hw]
    exact hv hw
  obtain ⟨C,hC⟩ := hf hg
  refine ⟨C,?_⟩
  filter_upwards [hC,he] with w hm hg hw k
  have hh := hm hw
  cases k
  · exact hh
  change V ρ (w+I*c.t) = _
  linarith only [hg hw,hh,explicit_difference hs b z w]


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.explicit_difference
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.explicit_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.explicit_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.field_pair
end XXZ.StringsIX.Resonance.Opp.Absolute
end
