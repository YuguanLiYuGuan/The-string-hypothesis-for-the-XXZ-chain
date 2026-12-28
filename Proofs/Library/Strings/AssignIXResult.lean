import StringsIX.AssignIXMass
import StringsIX.AssignIXHalf
import StringsIX.AssignIXOutput
import StringsIX.AssignIXMultiplicity

/-! The open-chain half normalization follows from the actual finite
root pairs and the row formula. No hypothesis on the parity of each
individual row density enters the proof. -/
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

theorem half_sum
    (hμ : Tendsto (roots G) (large w) (𝓝 ρ))
    (hρ : (ρ : Measure (OnePoint ℂ)).real univ = ν)
    (hr : (ρ : Measure (OnePoint ℂ)) = Rows.model embed u d l m) :
    HasSum (fun j => (l j:ℝ) * (2 * (m j).real (Subtype.val ⁻¹' Ioi (0:ℝ)))) ν := by
  have : IsFiniteMeasure (Rows.model embed u d l m) := hr ▸
    (show IsFiniteMeasure (ρ : Measure (OnePoint ℂ)) from inferInstance)
  have hpos := limit_half_bound hμ hρ (D:=Ioi 0) isOpen_Ioi (by intro x hx; simp only [mem_Ioi] at *; linarith)
  have hneg := limit_half_bound hμ hρ (D:=Iio 0) isOpen_Iio (by intro x hx; simp only [mem_Iio] at *; linarith)
  have hh := model_band (u:=u) (a:=d) (l:=l) (m:=m) (Ioi 0) isOpen_Ioi (2:ℝ)
  have hk := model_band (u:=u) (a:=d) (l:=l) (m:=m) (Iio 0) isOpen_Iio (2:ℝ)
  have htotal := total_rows (ν:=ν) (hr ▸ hρ : (Rows.model embed u d l m).real univ = ν)
  have he : HasSum (fun j => (l j:ℝ) * (2 * (m j).real (Subtype.val ⁻¹' Ioi (0:ℝ))) +
      (l j:ℝ) * (2 * (m j).real (Subtype.val ⁻¹' Iio (0:ℝ)))) (2*ν) := by
    refine (htotal.mul_left 2).congr_fun ?_
    intro j
    have hd : Disjoint (Subtype.val ⁻¹' Ioi (0:ℝ) : Set Base) (Subtype.val ⁻¹' Iio (0:ℝ)) :=
      Set.disjoint_left.mpr fun _ h k => (not_lt_of_ge (le_of_lt (show (0:ℝ) < _ from h))) k
    have hu : (Subtype.val ⁻¹' Ioi (0:ℝ) : Set Base) ∪ Subtype.val ⁻¹' Iio (0:ℝ) = univ := by
      exact eq_univ_of_forall fun x => (lt_or_gt_of_ne x.property).symm
    have ht := measureReal_union (μ:=m j) hd
      ((isOpen_Iio.preimage continuous_subtype_val).measurableSet)
    rw [hu] at ht
    rw [ht]
    ring
  rw [← hr] at hh hk
  have hx := he.unique (hh.add hk)
  rw [show ν = 2 * (ρ : Measure (OnePoint ℂ)).real (band (Ioi 0) univ) by linarith]
  exact hh

theorem reflecting_assignment
    (hμ : Tendsto (roots G) (large w) (𝓝 ρ))
    (hρ : (ρ : Measure (OnePoint ℂ)).real univ = ν)
    (hr : (ρ : Measure (OnePoint ℂ)) = Rows.model embed u d l m)
    (hl : ∀ j, 0 < l j) :
    ∃ (s : Plans u d l m (Ioi 0) 2 ν) (q : ℕ → ℕ), Coverage w s q ∧
      ∀ᶠ y in large w, OpenMatch (s.layout (q y.1)) (s.rect (q y.1)) (s.mesh (q y.1)) G y := by
  exact reflecting_strings hμ hρ hr hl (half_sum hμ hρ hr)

theorem twisted_assignment
    (hμ : Tendsto (roots P) (large w) (𝓝 ρ))
    (hρ : (ρ : Measure (OnePoint ℂ)).real univ = ν)
    (hr : (ρ : Measure (OnePoint ℂ)) = Rows.model embed u d l m)
    (hl : ∀ j, 0 < l j) :
    ∃ (s : Plans u d l m univ 1 ν) (q : ℕ → ℕ), Coverage w s q ∧
      ∀ᶠ y in large w, PeriodicMatch (s.layout (q y.1)) (s.rect (q y.1)) (s.mesh (q y.1)) P y := by
  have : IsFiniteMeasure (Rows.model embed u d l m) := hr ▸
    (show IsFiniteMeasure (ρ : Measure (OnePoint ℂ)) from inferInstance)
  apply twisted_strings hμ hρ hr hl
  rw [hr] at hρ
  simpa only [one_mul,preimage_univ] using total_rows hρ

#print axioms half_sum
#print axioms reflecting_assignment
#print axioms twisted_assignment
end XXZ.StringsIX.Resonance.Opp.Absolute
end
