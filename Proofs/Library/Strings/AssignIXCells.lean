import StringsIX.LineIXSum
import StringsIX.LineIXAssignment

/-! Aggregate capacity from centre sets. Several string positions can
share a single angle. The proof first splits a row by centre cell, then
sums over its distinct positions, before using the countable row sum. -/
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


structure Cells (Φ : G → H → X) (u : J → G) (a : G) (l : J → ℕ)
    (m : J → Measure H) (A : Layout T C) (B : C → Set X) (scale : ℝ)
    (r : T → J) (S : T → Set H) : Prop where
  lengths : ∀ g, A.len g = l (r g)
  sets : ∀ g, MeasurableSet (S g)
  separate : ∀ g g', g ≠ g' → r g = r g' → Disjoint (S g) (S g')
  quota : ∀ g, scale * A.mass g ≤ (m (r g)).real (S g)
  inside : ∀ g (i : Fin (A.len g)) x, x ∈ S g →
    Φ (u (r g) + (i.val+1) • a) x ∈ interior (B (A.box g i))

omit [Fintype T] [Countable J] in
theorem cell_sum (c : C) (g : T) (j : J) (hg : A.len g = l j)
    (w : ℝ) :
    A.occurrences g c * w =
      ∑ i : Fin (l j), if A.box g ((finCongr hg).symm i) = c then w else 0 := by
  rw [← Equiv.sum_comp (finCongr hg)]
  simp only [Equiv.symm_apply_apply]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  simp [occurrences,Fintype.card_subtype]

theorem Cells.row_bound (h : Cells Φ u a l m A B scale r S)
    (hm : ∀ z, Measurable (Φ z)) (c : C) (j : J) :
    (∑ g ∈ Finset.univ.filter (fun g => r g = j),
      scale * (A.occurrences g c * A.mass g)) ≤
      (Rows.row Φ (u j) a (l j) (m j)).real (interior (B c)) := by
  let s := Finset.univ.filter (fun g => r g = j)
  have hj (g) (hg : g ∈ s) := (Finset.mem_filter.mp hg).2
  let e (g : T) (hg : g ∈ s) := finCongr ((h.lengths g).trans (congrArg l (hj g hg)))
  let b (i : Fin (l j)) (g : T) := ∃ hg : g ∈ s, A.box g ((e g hg).symm i) = c
  have loc (g : T) (hg : g ∈ s) :
      scale * (A.occurrences g c * A.mass g) ≤
        ∑ i : Fin (l j), if b i g then (m j).real (S g) else 0 := by
    have hw := h.quota g
    rw [hj g hg] at hw
    have hf := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (A.occurrences g c))
    rw [mul_left_comm] at hf
    apply hf.trans
    rw [cell_sum c g j ((h.lengths g).trans (congrArg l (hj g hg)))]
    apply Finset.sum_le_sum
    intro i _
    split
    · rename_i hb
      rw [ite_eq_left (show b i g from ⟨hg,hb⟩)]
    split
    · exact measureReal_nonneg
    exact le_rfl
  apply (Finset.sum_le_sum loc).trans
  rw [Finset.sum_comm]
  let f (i : Fin (l j)) := Φ (u j + (i.val+1) • a)
  have (i : Fin (l j)) : IsFiniteMeasure ((m j).map (f i)) := inferInstance
  have : IsFiniteMeasure (Measure.sum fun i => (m j).map (f i)) := inferInstance
  change _ ≤ (Measure.sum fun i => (m j).map (f i)).real _
  rw [← (Rows.horizontal (ν:=fun i => (m j).map (f i)) (interior (B c))).tsum_eq,tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  rw [map_measureReal_apply (hm _) isOpen_interior.measurableSet,← Finset.sum_filter]
  let v := s.filter (b i)
  have hv (g) (hg : g ∈ v) : g ∈ s := (Finset.mem_filter.mp hg).1
  have hd : Set.PairwiseDisjoint (↑v) S := fun g hg g' hg' hh =>
    h.separate g g' hh ((hj g (hv g hg)).trans (hj g' (hv g' hg')).symm)
  rw [← measureReal_biUnion_finset hd (fun g _ => h.sets g)]
  apply measureReal_mono
  rintro x hx
  obtain ⟨g,hg,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hgs,hbox⟩ := (Finset.mem_filter.mp hg).2
  have ht := h.inside g ((e g hgs).symm i) x hx
  rw [hbox,hj g hgs] at ht
  exact ht
  exact measure_ne_top _ _

#print axioms cell_sum
#print axioms Cells.row_bound
end XXZ.StringsIX.Assign
end
