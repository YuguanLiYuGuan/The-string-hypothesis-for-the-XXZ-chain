import StringsIX.AssignIXPhysical
import StringsIX.AssignIXDemand

/-! The spherical convergence theorem now produces disjoint strings
in a fixed family of boxes satisfying the limit capacity inequalities.
The minus sign at a free end does not yield an additional index. -/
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


open XXZ.Annals.Matching XXZ.Annals.Matching.Layout Assign
local notation "Sph" => OnePoint ℂ
variable {T H : Type} [Fintype T] [Fintype H] {A : Layout T H} {B : H → Set Sph}
  {δ : ℝ} {y : Sigma Index}


variable {per : Bool} {d : Schedule Route.Interval} {hs : c.strip}

open TopologicalSpace
local instance : MetrizableSpace (OnePoint ℂ) :=
  (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3)
    (by rw [Complex.finrank_real_complex,Fintype.card_fin])).isEmbedding.metrizableSpace

theorem match_open_large {G : Frames false t a g} {w : Prob.Weights Index}
    (hμ : Tendsto (roots G) (large w) (𝓝 ρ))
    (hb : Boxes B) (hp : ∀ c z, cyl z ∈ B c → 0 < z.re)
    (cap : ∀ c, (1/2:ℝ) * A.weight c ≤ (ρ : Measure Sph).real (interior (B c)))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ y in large w, OpenMatch A B δ G y := by
  filter_upwards [(Prob.length w).eventually (eventually_gt_atTop 0),
    demand_mass A hδ hδ' (by norm_num : (0:ℝ) < 1/2) Sigma.fst hμ cap] with y hL hc
  exact open_match hL hb hp hc

theorem match_periodic_large {P : Frames true t a 0} {w : Prob.Weights Index}
    (hμ : Tendsto (roots P) (large w) (𝓝 ρ))
    (hb : Boxes B)
    (cap : ∀ c, A.weight c ≤ (ρ : Measure Sph).real (interior (B c)))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ y in large w, PeriodicMatch A B δ P y := by
  filter_upwards [(Prob.length w).eventually (eventually_gt_atTop 0),
    demand_mass (B:=B) A hδ hδ' (by norm_num : (0:ℝ) < 1) Sigma.fst hμ
      (fun c => by rw [one_mul]; exact cap c)] with y hL hc
  exact periodic_match hL hb hc

theorem Joint.assignments (j : Joint hs G P d ν b z)
    {D : H → Set Sph} (hb : Boxes B) (hp : ∀ c z, cyl z ∈ B c → 0 < z.re)
    (cap : ∀ c, (1/2:ℝ) * A.weight c ≤ (sourceLimit hs ν b : Measure Sph).real (interior (B c)))
    (hd : Boxes D)
    (hyp : ∀ c, A.weight c ≤ (sourceLimit hs ν b : Measure Sph).real (interior (D c)))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    (∀ᶠ y in large (G.activeWeights d Lst), OpenMatch A B δ G y) ∧
    (∀ᶠ y in large (P.activeWeights d Lst), PeriodicMatch A D δ P y) :=
  ⟨match_open_large j.open_limit hb hp cap hδ hδ',
   match_periodic_large j.twisted_limit hd hyp hδ hδ'⟩

#print axioms match_open_large
#print axioms match_periodic_large
#print axioms Joint.assignments
end XXZ.StringsIX.Resonance.Opp.Absolute
end
