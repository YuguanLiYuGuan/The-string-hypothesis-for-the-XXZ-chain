import StringsIX.AllIXFrames
import StringsIX.AllIXSector
import StringsIX.AllIXMix

/-! The rational-angle common law, first for any fixed choices of
prescribed bases and every converging sequence of sectors. -/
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

def miss {per : Bool} {t a g : ℝ} (F : Frames per t a g) (b : ℝ)
    (U : Set (FiniteMeasure (OnePoint ℂ))) : Loss :=
  sectorLoss F b (roots F ⁻¹' U)

theorem prescribed_losses (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B)
    (hG : Preset c G) (hP : Preset c P)
    {U : Set (FiniteMeasure (OnePoint ℂ))} (hU : U ∈ 𝓝 (sourceLimit hs ν b)) :
    Vanishes ν (miss G b U) ∧ Vanishes ν (miss P b U) := by
  constructor
  · intro m hm
    obtain ⟨_,d,_,_,hM,hB,h⟩ := fixed_joint hs hr ht hν hν' hc hm hG hP
    exact sectorLoss_limit G (roots G ⁻¹' U) hB hM (h.open_limit hU)
  intro m hm
  obtain ⟨_,d,_,_,hM,hB,h⟩ := fixed_joint hs hr ht hν hν' hc hm hG hP
  exact sectorLoss_limit P (roots P ⁻¹' U) hB hM (h.twisted_limit hU)

def fullLoss (b Δ z gL gR phase : ℝ) (per : Bool)
    (f g : Loss) (L : ℕ) :=
  ∑ k ∈ Finset.range (L+1), thermalWeights b Δ z gL gR phase per L k * Splice f g L k

variable {F : Frames false c.t (-a) (-g)} {Q : Frames true c.t (-φ) 0}

theorem full_limits (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B)
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hG : Preset c G) (hP : Preset c P) (hF : Preset c F) (hQ : Preset c Q)
    {U : Set (FiniteMeasure (OnePoint ℂ))} (hU : U ∈ 𝓝 (sourceLimit hs ν b)) :
    Tendsto (fullLoss b (Real.cos c.t) z a g 0 false (miss G b U) (miss F b U)) atTop (𝓝 0) ∧
    Tendsto (fullLoss b (Real.cos c.t) z 0 0 φ true (miss P b U) (miss Q b U)) atTop (𝓝 0) := by
  obtain ⟨kG,kP⟩ := prescribed_losses hs hr ht hν hν' hc hG hP hU
  obtain ⟨kF,kQ⟩ := prescribed_losses hs hr ht hν hν' hc hF hQ hU
  exact ⟨spliced _ _ _ _ _ _ _ hν' hz (sectorLoss_unit G _ _) (sectorLoss_unit F _ _) kG kF,
    spliced _ _ _ _ _ _ _ hν' hz (sectorLoss_unit P _ _) (sectorLoss_unit Q _ _) kP kQ⟩

#print axioms prescribed_losses
#print axioms full_limits
end XXZ.StringsIX.Resonance.Opp.Absolute
end
