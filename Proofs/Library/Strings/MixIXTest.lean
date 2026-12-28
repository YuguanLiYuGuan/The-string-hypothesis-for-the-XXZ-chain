import StringsIX.MixIXFail
import StringsIX.AssignIXResult

/-! Spin-sector gluing for the physical assignments.
The deterministic mesh may depend on the sign of the spin reversal;
the probability statements use the original, unreduced spin trace. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical BoundedContinuousFunction
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Selection.Joint.Laplace
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
local notation "Lst" => Route.last

variable {a g φ : ℝ} {G : Frames false c.t a g} {P : Frames true c.t φ 0}


open Ensemble AnnalsGibbs.Gibbs
variable {per : Bool} {Q : Frames per t a g} {Δ A C H : ℝ}

open Assign LineMeasures LineMeasures.Cylinder
variable {J : Type} [Countable J] {l : J → ℕ} {ξ : J → Measure Base}
  [∀ j, IsFiniteMeasure (ξ j)] [∀ j, NullSingletonClass (ξ j)]
  {u : J → Angle} {step : Angle}

variable {D : Set ℝ} {factor : ℝ}
def loss_test (p : Plans u step l ξ D factor ν) (q : ℕ → ℕ)
    (success : Sigma Index → Prop) (ε : ℝ) := {y : Sigma Index |
  success y ∧ (((count y - requested p.layout p.mesh (q y.1) y.1:ℕ):ℝ) / y.1) < ε}

theorem Coverage.test {p : Plans u step l ξ D factor ν} {q : ℕ → ℕ}
    {w : Prob.Weights Index} (h : Coverage w p q)
    {success : Sigma Index → Prop} (ha : ∀ᶠ y in large w, success y)
    {ε : ℝ} (he : 0 < ε) :
    loss_test p q success ε ∈ large w :=
  ha.and (h.missing.eventually (gt_mem_nhds he))

def open_test (G : Frames false t a g) (s : Plans u step l ξ (Ioi 0) 2 ν)
    (q : ℕ → ℕ) (ε : ℝ) :=
  loss_test s q (fun y => OpenMatch (s.layout (q y.1)) (s.rect (q y.1))
    (s.mesh (q y.1)) G y) ε

def twisted_test (P : Frames true t a 0) (s : Plans u step l ξ univ 1 ν)
    (q : ℕ → ℕ) (ε : ℝ) :=
  loss_test s q (fun y => PeriodicMatch (s.layout (q y.1)) (s.rect (q y.1))
    (s.mesh (q y.1)) P y) ε

#print axioms Coverage.test
end XXZ.StringsIX.Resonance.Opp.Absolute
end
