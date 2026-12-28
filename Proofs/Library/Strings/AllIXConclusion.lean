import StringsIX.AllIXCouple

/-! Both ensembles on the sphere, with a common limit independent of
the boundary parameters. Identification with the prescribed densities
of the thermodynamic equations is a separate step. -/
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
open scoped Classical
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


open Ensemble

theorem common_ensembles (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (z : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)),
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
      Common hs ν b ρ ∧
      ∀ a g φ : ℝ, ∃ (G : Frames false c.t a g) (P : Frames true c.t φ 0)
        (F : Frames false c.t (-a) (-g)) (Q : Frames true c.t (-φ) 0),
        Preset c G ∧ Preset c P ∧ Preset c F ∧ Preset c Q ∧
        ∀ U ∈ 𝓝 ρ, Vanishes ν (miss G b U) ∧ Vanishes ν (miss P b U) ∧
          Tendsto (fullLoss b (Real.cos c.t) z a g 0 false (miss G b U) (miss F b U)) atTop (𝓝 0) ∧
          Tendsto (fullLoss b (Real.cos c.t) z 0 0 φ true (miss P b U) (miss Q b U)) atTop (𝓝 0) := by
  obtain ⟨z,⟨hz,hD⟩,_⟩ := field_unique b (Real.cos c.t) hν hν'
  obtain ⟨ρ,hρ,_⟩ := all_chains hs hr ht hν hν' hc
  have he := hρ.data.eq_limit
  subst ρ
  refine ⟨z,_,hz,hD,hρ,?_⟩
  intro a g φ
  obtain ⟨G,hG⟩ := Frames.select hr c.hn false a g c.p c.s c.hs
  obtain ⟨P,hP⟩ := Frames.select hr c.hn true φ 0 c.p c.s c.hs
  obtain ⟨F,hF⟩ := Frames.select hr c.hn false (-a) (-g) c.p c.s c.hs
  obtain ⟨Q,hQ⟩ := Frames.select hr c.hn true (-φ) 0 c.p c.s c.hs
  refine ⟨G,P,F,Q,hG,hP,hF,hQ,?_⟩
  intro U hU
  obtain ⟨kG,kP⟩ := prescribed_losses (G:=G) (P:=P) hs hr ht hν hν' hc hG hP hU
  exact ⟨kG,kP, full_limits (G:=G) (P:=P) (F:=F) (Q:=Q) hs hr ht hν hν' hc hD hG hP hF hQ hU⟩

#print axioms common_ensembles
end XXZ.StringsIX.Resonance.Opp.Absolute
end
