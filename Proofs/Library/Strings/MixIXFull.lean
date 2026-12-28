import StringsIX.MixIXTest

/-! Reducing the proof of both Gibbs statements to a single formula
for the common spherical limit. -/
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

def FullG (G : Frames false c.t a g) (F : Frames false c.t (-a) (-g))
    (b z ν : ℝ) (u : J → Angle) (step : Angle) (l : J → ℕ) (ξ : J → Measure Base) :=
  ∃ (S T : Plans u step l ξ (Ioi 0) 2 ν) (q r : ℕ → ℕ),
    Coverage (combined G b (Real.cos c.t) z a g 0) S q ∧
    Coverage (combined F b (Real.cos c.t) z a g 0) T r ∧
    ∀ ε > (0:ℝ), Tendsto (fullLoss b (Real.cos c.t) z a g 0 false
      (sectorLoss G b (open_test G S q ε))
      (sectorLoss F b (open_test F T r ε))) atTop (𝓝 0)

def FullP (P : Frames true c.t φ 0) (R : Frames true c.t (-φ) 0)
    (b z ν : ℝ) (u : J → Angle) (step : Angle) (l : J → ℕ) (ξ : J → Measure Base) :=
  ∃ (S T : Plans u step l ξ (univ) 1 ν) (q r : ℕ → ℕ),
    Coverage (combined P b (Real.cos c.t) z 0 0 φ) S q ∧
    Coverage (combined R b (Real.cos c.t) z 0 0 φ) T r ∧
    ∀ ε > (0:ℝ), Tendsto (fullLoss b (Real.cos c.t) z 0 0 φ true
      (sectorLoss P b (twisted_test P S q ε))
      (sectorLoss R b (twisted_test R T r ε))) atTop (𝓝 0)

theorem full_assigned (hν : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hG : ∀ U ∈ 𝓝 ρ, Vanishes ν (miss G b U))
    (hF : ∀ U ∈ 𝓝 ρ, Vanishes ν (miss F b U))
    (hP : ∀ U ∈ 𝓝 ρ, Vanishes ν (miss P b U))
    (hR : ∀ U ∈ 𝓝 ρ, Vanishes ν (miss R b U))
    (ht : (ρ : Measure (OnePoint ℂ)).real univ = ν)
    (he : (ρ : Measure (OnePoint ℂ)) = Rows.model embed u step l ξ)
    (hl : ∀ j, 0 < l j) :
    FullG G F b z ν u step l ξ ∧ FullP P R b z ν u step l ξ := by
  constructor
  · obtain ⟨S,q,hq,ha⟩ := reflecting_assignment
      (combined_weak (A:=a) (C:=g) (H:=0) hν hz hG) ht he hl
    obtain ⟨T,r,hr,hb⟩ := reflecting_assignment
      (combined_weak (A:=a) (C:=g) (H:=0) hν hz hF) ht he hl
    exact ⟨S,T,q,r,hq,hr,fun ε hε => full_good (hq.test ha hε) (hr.test hb hε)⟩
  obtain ⟨S,q,hq,ha⟩ := twisted_assignment
    (combined_weak (A:=0) (C:=0) (H:=φ) hν hz hP) ht he hl
  obtain ⟨T,r,hr,hb⟩ := twisted_assignment
    (combined_weak (A:=0) (C:=0) (H:=φ) hν hz hR) ht he hl
  exact ⟨S,T,q,r,hq,hr,fun ε hε => full_good (hq.test ha hε) (hr.test hb hε)⟩

#print axioms full_assigned
end XXZ.StringsIX.Resonance.Opp.Absolute
end
