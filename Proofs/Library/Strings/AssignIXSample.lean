import StringsIX.AssignIXPlans
import StringsIX.AssignIXGeometry

/-! If the limiting measure has the row formula, every fixed finite
quota plan applies to the actual eigenlines in either ensemble. -/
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

local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point


open Assign LineMeasures LineMeasures.Cylinder
variable {t a g b ν : ℝ} {ι : Bool} {w : Prob.Weights Index}
  {ρ : FiniteMeasure (OnePoint ℂ)} {G : Frames false t a g} {P : Frames true t a 0}
  {J : Type} [Countable J] {l : J → ℕ} {m : J → Measure Base}
  [∀ j, IsFiniteMeasure (m j)] {u : J → Angle} {d : Angle}


def count (y : Sigma Index) := (y.2.1:ℕ)

theorem mass_limit {Q : Frames ι t a g}
    (hμ : Tendsto (roots Q) (large w) (𝓝 ρ))
    (hρ : (ρ : Measure (OnePoint ℂ)).real univ = ν) :
    Tendsto (fun y => (count y:ℝ) / y.1) (large w) (𝓝 ν) := by
  rw [← hρ]
  have ht : Tendsto (fun y => (roots Q y : Measure (OnePoint ℂ)).real univ)
      (large w) (𝓝 ((ρ : Measure (OnePoint ℂ)).real univ)) :=
    (NNReal.continuous_coe.tendsto _).comp hμ.mass
  apply ht.congr'
  filter_upwards [(Prob.length w).eventually (eventually_gt_atTop 0)] with y hL
  obtain ⟨μ,_,hi,he⟩ := represents_roots (G:=Q) (y:=y) hL
  rw [← he,sphere_mass]
  exact hi.2.1

theorem periodic_plan
    (hμ : Tendsto (roots P) (large w) (𝓝 ρ))
    (hr : (ρ : Measure (OnePoint ℂ)) = Rows.model embed u d l m)
    (s : Plans u d l m univ 1 ν) (n : ℕ) :
    ∀ᶠ y in large w, PeriodicMatch (s.layout n) (s.rect n) (s.mesh n) P y := by
  have : IsFiniteMeasure (Rows.model embed u d l m) := hr ▸
    (show IsFiniteMeasure (ρ : Measure (OnePoint ℂ)) from inferInstance)
  refine match_periodic_large hμ (s.boxes n) ?_ ((s.rad n).trans (s.small n)) (s.upper n)
  intro c
  rw [hr]
  have hh := design_cap (η:=s.mesh n) (m:=m) s.region s.lengths s.pos (s.rad n) c
  rw [inv_one,one_mul] at hh
  exact hh

theorem open_plan
    (hμ : Tendsto (roots G) (large w) (𝓝 ρ))
    (hr : (ρ : Measure (OnePoint ℂ)) = Rows.model embed u d l m)
    (s : Plans u d l m (Ioi 0) 2 ν) (n : ℕ) :
    ∀ᶠ y in large w, OpenMatch (s.layout n) (s.rect n) (s.mesh n) G y := by
  have : IsFiniteMeasure (Rows.model embed u d l m) := hr ▸
    (show IsFiniteMeasure (ρ : Measure (OnePoint ℂ)) from inferInstance)
  refine match_open_large hμ (s.boxes n) ?_ ?_ ((s.rad n).trans (s.small n)) (s.upper n)
  · intro c z hz
    exact ((band_iff _).mp hz).1.1
  intro c
  rw [hr, one_div]
  exact design_cap s.region s.lengths s.pos (s.rad n) c

#print axioms mass_limit
#print axioms periodic_plan
#print axioms open_plan
end XXZ.StringsIX.Resonance.Opp.Absolute
end
