import StringsIX.AssignIXTestLimit
import StringsIX.AssignIXSample

/-! §6 individual root assignment. The fixed and full Gibbs laws are
both allowed. Endpoints, reflection, the all-types maximum and the
per-type limits use the same deterministic diagonal. -/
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
open scoped BoundedContinuousFunction Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point


open Assign LineMeasures LineMeasures.Cylinder
variable {t a g b ν : ℝ} {ι : Bool} {w : Prob.Weights Index}
  {ρ : FiniteMeasure (OnePoint ℂ)} {G : Frames false t a g} {P : Frames true t a 0}
  {J : Type} [Countable J] {l : J → ℕ} {m : J → Measure Base}
  [∀ j, IsFiniteMeasure (m j)] {u : J → Angle} {d : Angle}


variable [∀ j, NullSingletonClass (m j)] {D : Set ℝ} {factor : ℝ}

structure Coverage (w : Prob.Weights Index) (s : Plans u d l m D factor ν) (q : ℕ → ℕ) : Prop where
  index : Tendsto q atTop atTop
  mesh : Tendsto (s.mesh ∘ q) atTop (𝓝 0)
  missing : Tendsto (fun y : Sigma Index =>
    (((count y - requested s.layout s.mesh (q y.1) y.1:ℕ):ℝ) / y.1))
    (large w) (𝓝 0)
  centres : ∀ j (f : ℝ →ᵇ ℝ), Tendsto (fun L => s.centre_test (q L) L j f) atTop
    (𝓝 (factor * ∫ x in (Subtype.val ⁻¹' D : Set Base), f x.val ∂m j))

theorem assemble_coverage
    {Q : Frames ι t a g} (hμ : Tendsto (roots Q) (large w) (𝓝 ρ))
    (hρ : (ρ : Measure (OnePoint ℂ)).real univ = ν)
    (hν : HasSum (fun j => (l j:ℝ) * (factor * (m j).real (Subtype.val ⁻¹' D))) ν)
    (s : Plans u d l m D factor ν) {event : ℕ → Sigma Index → Prop}
    (h : ∀ n, ∀ᶠ y in large w, event n y) :
    ∃ q : ℕ → ℕ, Coverage w s q ∧ ∀ᶠ y in large w, event (q y.1) y := by
  obtain ⟨q,hq,hf,hsel⟩ := Assign.schedule s.layout h
  exact ⟨q,⟨hq,s.hmesh.comp hq,
    omissions s.layout s.mesh (mass_limit hμ hρ) s.hmesh s.covered hq hf,
    s.centre_limit hν hq hf⟩,hsel⟩

theorem twisted_strings
    (hμ : Tendsto (roots P) (large w) (𝓝 ρ))
    (hρ : (ρ : Measure (OnePoint ℂ)).real univ = ν)
    (hr : (ρ : Measure (OnePoint ℂ)) = Rows.model embed u d l m)
    (hl : ∀ j, 0 < l j)
    (hν : HasSum (fun j => (l j:ℝ) * (1 * (m j).real (Subtype.val ⁻¹' univ))) ν) :
    ∃ (s : Plans u d l m univ 1 ν) (q : ℕ → ℕ), Coverage w s q ∧
      ∀ᶠ y in large w, PeriodicMatch (s.layout (q y.1)) (s.rect (q y.1)) (s.mesh (q y.1)) P y := by
  obtain ⟨s⟩ := plans u d hl isOpen_univ (by norm_num : (0:ℝ) < 1) hν
  exact ⟨s,assemble_coverage (event:=fun n => PeriodicMatch (s.layout n) (s.rect n) (s.mesh n) P)
    hμ hρ hν s (periodic_plan hμ hr s)⟩

theorem reflecting_strings
    (hμ : Tendsto (roots G) (large w) (𝓝 ρ))
    (hρ : (ρ : Measure (OnePoint ℂ)).real univ = ν)
    (hr : (ρ : Measure (OnePoint ℂ)) = Rows.model embed u d l m)
    (hl : ∀ j, 0 < l j)
    (hν : HasSum (fun j => (l j:ℝ) * (2 * (m j).real (Subtype.val ⁻¹' (Ioi 0)))) ν) :
    ∃ (s : Plans u d l m (Ioi 0) 2 ν) (q : ℕ → ℕ), Coverage w s q ∧
      ∀ᶠ y in large w, OpenMatch (s.layout (q y.1)) (s.rect (q y.1)) (s.mesh (q y.1)) G y := by
  obtain ⟨s⟩ := plans u d hl isOpen_Ioi (by norm_num : (0:ℝ) < 2) hν
  exact ⟨s,assemble_coverage (event:=fun n => OpenMatch (s.layout n) (s.rect n) (s.mesh n) G)
    hμ hρ hν s (open_plan hμ hr s)⟩

#print axioms assemble_coverage
#print axioms twisted_strings
#print axioms reflecting_strings
end XXZ.StringsIX.Resonance.Opp.Absolute
end
