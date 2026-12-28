import StringsIX.AbsIXResult
import StringsIX.ThermoEnsemble

/-! A bad event for any sector at a single volume, without a choice
of route or a requirement that this sector be near the typical filling. -/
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


open AnnalsGibbs.Gibbs
variable {per : Bool} (F : Frames per t a g) (S : Set (Sigma Index))

def sectorLoss (F : Frames per t a g) (b : ℝ) (S : Set (Sigma Index)) (L : ℕ)
    (k : Fin (L+1)) :=
  ∑ i : Sector L k, if (⟨L, k, i⟩ : Sigma Index) ∈ S then 0 else
    boltzmann (fun j : Sector L k => -b * F.energy L ⟨k,j⟩) i

theorem sectorLoss_unit (b : ℝ) (L : ℕ) (k : Fin (L+1)) :
    sectorLoss F b S L k ∈ Icc (0:ℝ) 1 := by
  let : Nonempty (Sector L k) := sector_index_nonempty (Nat.le_of_lt_succ k.2)
  constructor
  · apply Finset.sum_nonneg
    intro i _
    split <;> first | exact le_rfl | exact boltzmann_nonneg _ _
  rw [← sum_boltzmann (fun i : Sector L k => -b * F.energy L ⟨k,i⟩)]
  apply Finset.sum_le_sum
  intro i _
  split <;> first | exact le_rfl | exact boltzmann_nonneg _ _

theorem sectorLoss_eq (d : Schedule Route.Interval) (L : ℕ) :
    sectorLoss F (d.coupling Lst) S L (d.m Lst L) =
      Prob.fail (F.activeWeights d Lst) S L := by
  have h := d.push F.energy Lst L (fun i => if (⟨L,i⟩ : Sigma Index) ∈ S then 0 else 1)
  simp only [mul_ite,mul_zero,mul_one] at h
  exact h.symm

theorem sectorLoss_limit {d : Schedule Route.Interval}
    (hb : d.coupling Lst = b) (hm : d.m Lst = m)
    (h : S ∈ large (F.activeWeights d Lst)) :
    Tendsto (fun L => sectorLoss F b S L (m L)) atTop (𝓝 0) := by
  subst b m
  simp_rw [sectorLoss_eq]
  exact h

#print axioms sectorLoss_unit
#print axioms sectorLoss_eq
#print axioms sectorLoss_limit
end XXZ.StringsIX.Resonance.Opp.Absolute
end
