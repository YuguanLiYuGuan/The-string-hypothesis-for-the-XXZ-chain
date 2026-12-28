import StringsIX.AssignIXCells

/-! Summation over all retained cells and all string types. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout
open XXZ.StringsIX.LineMeasures MeasureTheory Filter Set
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 880000

variable {T C J X H G : Type} [Fintype T] [Countable J]
    [MeasurableSpace H] [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [AddCommGroup G] {Φ : G → H → X} {A : Layout T C} {B : C → Set X}
    {l : J → ℕ} {u : J → G} {a : G} {m : J → Measure H} [∀ j, IsFiniteMeasure (m j)]
    {scale : ℝ} {r : T → J} {S : T → Set H}


theorem Cells.capacity (h : Cells Φ u a l m A B scale r S)
    (hm : ∀ z, Measurable (Φ z))
    [hf : IsFiniteMeasure (Rows.model Φ u a l m)] (c : C) :
    scale * A.weight c ≤ (Rows.model Φ u a l m).real (interior (B c)) := by
  let t := Finset.univ.image r
  have hg : ∀ i ∈ Finset.univ, r i ∈ t := fun i hi => Finset.mem_image_of_mem r hi
  rw [weight,Finset.mul_sum,← Finset.sum_fiberwise_of_maps_to hg]
  apply (Finset.sum_le_sum (s := t) (fun j _ => h.row_bound hm c j)).trans
  have : IsFiniteMeasure (Measure.sum fun j => Rows.row Φ (u j) a (l j) (m j)) := hf
  have hsum := Rows.horizontal (ν := fun j => Rows.row Φ (u j) a (l j) (m j))
    (interior (B c))
  exact (hsum.summable.sum_le_tsum t (fun _ _ => measureReal_nonneg)).trans_eq hsum.tsum_eq

#print axioms Cells.capacity
end XXZ.StringsIX.Assign
end
