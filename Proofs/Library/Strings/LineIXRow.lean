import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Abel

/-! In the candidate measure, count vertices with multiplicity,
including shared heights. Cancellation concerns the two copies of
the same horizontal measure, not their representatives on the cylinder. -/
noncomputable section
namespace XXZ.StringsIX.LineMeasures
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 650000

variable {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {L : G → Set X} {a q : G}

namespace Rows
open scoped Classical
variable {J H : Type*} [MeasurableSpace H] {π : X → H} {Φ : G → H → X}

def row (Φ : G → H → X) (u a : G) (l : ℕ) (m : Measure H) : Measure X :=
  Measure.sum fun k : Fin l => m.map (Φ (u+(k.val+1) • a))

theorem mass (hΦ : ∀ z, Measurable (Φ z)) (u a : G) (l : ℕ) (m : Measure H) :
    row Φ u a l m univ = l * m univ := by
  simp [row,Measure.sum_apply_of_countable,tsum_fintype,Measure.map_apply,hΦ]

theorem line {m : Measure H} [IsFiniteMeasure m] (hΦ : ∀ z, Measurable (Φ z))
    (hp : ∀ z r, π (Φ z r) = r)
    (hL : ∀ z, MeasurableSet (L z)) (hl : ∀ x z r, Φ z r ∈ L x ↔ x = z)
    (hπ : Measurable π) (u a z : G) (l : ℕ) {S : Set H} (hS : MeasurableSet S) :
    (row Φ u a l m).real ((π ⁻¹' S) ∩ L z) =
      ∑ k ∈ Finset.range l, if z = u+(k+1) • a then m.real S else 0 := by
  classical
  have hs := (hπ hS).inter (hL z)
  simp only [row,measureReal_def,Measure.sum_apply_of_countable]
  rw [ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),tsum_fintype,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.map_apply (hΦ _) hs]
  have he (v : G) :
      Φ v ⁻¹' ((π ⁻¹' S) ∩ L z) = if z = v then S else ∅ := by
    ext r
    by_cases h : z = v <;> simp [hp,hl,h]
  rw [he]
  split <;> simp

theorem jump {m : Measure H} [IsFiniteMeasure m] (hΦ : ∀ z, Measurable (Φ z))
    (hp : ∀ z r, π (Φ z r) = r)
    (hL : ∀ z, MeasurableSet (L z)) (hl : ∀ x z r, Φ z r ∈ L x ↔ x = z)
    (hπ : Measurable π) (u a z : G) (l : ℕ) {S : Set H} (hS : MeasurableSet S) :
    (row Φ u a l m).real ((π ⁻¹' S) ∩ L z) -
    (row Φ u a l m).real ((π ⁻¹' S) ∩ L (z+a)) =
    (if z = u+l • a then m.real S else 0) - (if z = u then m.real S else 0) := by
  rw [line hΦ hp hL hl hπ _ _ _ _ hS,line hΦ hp hL hl hπ _ _ _ _ hS]
  have he (k : ℕ) : z+a = u+(k+1) • a ↔ z=u+k • a := by
    rw [succ_nsmul,← add_assoc,add_left_inj]
  simp_rw [he]
  rw [← Finset.sum_sub_distrib]
  simpa using Finset.sum_range_sub (fun i => if z=u+i • a then m.real S else 0) l

#print axioms jump
#print axioms mass
end Rows
end XXZ.StringsIX.LineMeasures
end
