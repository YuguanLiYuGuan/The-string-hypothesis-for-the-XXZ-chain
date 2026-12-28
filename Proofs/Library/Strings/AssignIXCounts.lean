import StringsIX.GridIXCounts
import StringsIX.LineIXAssignment

/-! Counting representatives of reflection orbits on the cylinder.
Use the actual factor indices, including a separate index for each
occurrence at a multiple root. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set Complex XXZ.Annals.Matching XXZ.Annals.Matching.Layout
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 760000

local notation "Sph" => OnePoint ℂ
variable {G C : Type} {B : C → Set Sph}

def cyl (x : ℂ) : Sph := ↑(exp x)
def turn (x : ℂ) := if 0 < x.re then x else -x

theorem supply_sum {ι : Type} [Fintype ι] (u : ι → Sph) (c : C) :
    (supply u B c : ℝ) = ∑ i, if u i ∈ B c then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [supply, Fintype.card_subtype]

theorem positions_supply {ι : Type} [Fintype ι] (u : ι → ℂ) (j k d L : ℕ)
    (c : C) (hb : MeasurableSet (B c))
    (h0 : (↑(0:ℂ) : Sph) ∉ B c) (hi : OnePoint.infty ∉ B c)
    (h : IsFiniteMeasure (rootMeasure d L
      (positions u (project id) origin infinity j k))) :
    (onSphere _ h : Measure Sph).real (B c) =
      ((d:ℝ)*L)⁻¹ * (supply (cyl ∘ u) B c:ℝ) := by
  change (Measure.map coordinate _).real _ = _
  rw [map_measureReal_apply coordinate.measurable hb, GridIX.atomic_count, supply_sum]
  congr 1
  have hh {X : Type} [Fintype X] (f : X → Point) :
      ((Finset.univ.filter (fun i => f i ∈ coordinate ⁻¹' B c)).card:ℝ) =
        ∑ i, if f i ∈ coordinate ⁻¹' B c then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hh,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hp : origin ∉ coordinate ⁻¹' B c := h0
  have hq : infinity ∉ coordinate ⁻¹' B c := hi
  refine Eq.trans ?_ (add_zero _)
  refine congrArg₂ (· + ·) rfl ?_
  refine Eq.trans ?_ (add_zero (0:ℝ))
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_eq_zero fun _ _ => ite_eq_right hp
  exact Finset.sum_eq_zero fun _ _ => ite_eq_right hq

theorem turn_hits (x : ℂ) (c : C) (hp : ∀ z, cyl z ∈ B c → 0 < z.re) :
    (if cyl x ∈ B c then (1:ℝ) else 0) + (if cyl (-x) ∈ B c then 1 else 0) =
    if cyl (turn x) ∈ B c then 1 else 0 := by
  by_cases h : 0 < x.re
  · have ht : cyl (-x) ∉ B c := fun he =>
      (not_lt_of_ge (show (-x).re ≤ 0 by simpa using h.le)) (hp _ he)
    simp only [turn,ite_eq_left h, ite_eq_right ht, add_zero]
  have ht : cyl x ∉ B c := fun he => h (hp _ he)
  simp only [turn,ite_eq_right h, ite_eq_right ht, zero_add]

theorem turn_supply {k : ℕ} (u : Fin k → ℂ) (c : C)
    (hp : ∀ z, cyl z ∈ B c → 0 < z.re) :
    (supply (cyl ∘ both u) B c:ℝ) = supply (cyl ∘ turn ∘ u) B c := by
  rw [supply_sum,supply_sum,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => turn_hits (u i) c hp

#print axioms positions_supply
#print axioms turn_hits
#print axioms turn_supply
end XXZ.StringsIX.Assign
end
