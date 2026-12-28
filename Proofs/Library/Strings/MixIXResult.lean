import StringsIX.MixIXFull
import StringsIX.AllIXConclusion

/-! For prescribed physical boundary data the same line identity suffices for
both the canonical and the grand canonical string assignments. -/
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

variable {F : Frames false c.t (-a) (-g)} {R : Frames true c.t (-φ) 0} {hs : c.strip}

def Fixed (G : Frames false c.t a g) (P : Frames true c.t φ 0)
    (d : Schedule Route.Interval) (ν : ℝ) (u : J → Angle) (step : Angle)
    (l : J → ℕ) (ξ : J → Measure Base) :=
  (∃ (S : Plans u step l ξ (Ioi 0) 2 ν) (q : ℕ → ℕ),
    Coverage (G.activeWeights d Lst) S q ∧
      ∀ᶠ y in large (G.activeWeights d Lst),
        OpenMatch (S.layout (q y.1)) (S.rect (q y.1)) (S.mesh (q y.1)) G y) ∧
  (∃ (S : Plans u step l ξ univ 1 ν) (q : ℕ → ℕ),
    Coverage (P.activeWeights d Lst) S q ∧
      ∀ᶠ y in large (P.activeWeights d Lst),
        PeriodicMatch (S.layout (q y.1)) (S.rect (q y.1)) (S.mesh (q y.1)) P y)

theorem assigned_ensembles (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B)
    (he : (sourceLimit hs ν b : Measure (OnePoint ℂ)) = Rows.model embed u step l ξ)
    (hl : ∀ j, 0 < l j)
    (hG : Preset c G) (hP : Preset c P) (hF : Preset c F) (hR : Preset c R) :
    ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
      FullG G F b z ν u step l ξ ∧ FullP P R b z ν u step l ξ ∧
      ∀ m : (L : ℕ) → Fin (L+1), Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) →
        ∃ d : Schedule Route.Interval, d.m Lst = m ∧ d.coupling Lst = b ∧
          Joint hs G P d ν b z ∧ Fixed G P d ν u step l ξ := by
  obtain ⟨z,⟨hz,hD⟩,huniq⟩ := field_unique b (Real.cos c.t) hν hν'
  obtain ⟨ρ,hρ,_⟩ := all_chains hs hr ht hν hν' hc
  have hlim := hρ.data.eq_limit
  subst ρ
  have hm : (sourceLimit hs ν b : Measure (OnePoint ℂ)).real univ = ν := hρ.total
  have hd := fun {U : Set (FiniteMeasure (OnePoint ℂ))} (hU : U ∈ 𝓝 (sourceLimit hs ν b)) =>
    prescribed_losses (G:=G) (P:=P) hs hr ht hν hν' hc hG hP hU
  have hf := fun {U : Set (FiniteMeasure (OnePoint ℂ))} (hU : U ∈ 𝓝 (sourceLimit hs ν b)) =>
    prescribed_losses (G:=F) (P:=R) hs hr ht hν hν' hc hF hR hU
  obtain ⟨x,y⟩ := full_assigned (G:=G) (P:=P) (F:=F) (R:=R) hν' hD
    (fun _ hU => (hd hU).1) (fun _ hU => (hf hU).1)
    (fun _ hU => (hd hU).2) (fun _ hU => (hf hU).2) hm he hl
  refine ⟨z,hz,hD,x,y,?_⟩
  intro m hM
  obtain ⟨w,d,hw,hW,hdm,hdb,h⟩ := fixed_joint hs hr ht hν hν' hc hM hG hP
  have hwz := huniq w ⟨hw,hW⟩
  subst w
  exact ⟨d,hdm,hdb,h,reflecting_assignment h.open_limit hm he hl,
    twisted_assignment h.twisted_limit hm he hl⟩

#print axioms assigned_ensembles
end XXZ.StringsIX.Resonance.Opp.Absolute
end
