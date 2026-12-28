import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected

/-! Step 70, step70_assignment.md §3. Use the connected components
of a finite union of closed balls. Tangencies require no choice of
orientation. Each component is compact and its frontier is outside
every open ball, including the balls in all other components. -/
noncomputable section
open Set Metric
open scoped Classical
namespace XXZ.Step70.Angles.Assignment.Discs

variable {X ι : Type*} [NormedAddCommGroup X]
  {I J : Finset ι} {c : ι → X} {r : ι → ℝ} {x : X} {i : ι} {K L : Set X}

def carrier (I : Finset ι) (c : ι → X) (r : ι → ℝ) : Set X :=
  ⋃ i ∈ I, closedBall (c i) (r i)

def components (I : Finset ι) (c : ι → X) (r : ι → ℝ) : Finset (Set X) :=
  I.image (fun i => connectedComponentIn (carrier I c r) (c i))

def labels (I : Finset ι) (c : ι → X) (K : Set X) : Finset ι :=
  I.filter fun i => c i ∈ K

theorem mem_carrier_iff : x ∈ carrier I c r ↔ ∃ i ∈ I, x ∈ closedBall (c i) (r i) :=
  by simp only [carrier,mem_iUnion,exists_prop]

omit [NormedAddCommGroup X] in
theorem mem_labels : i ∈ labels I c K ↔ i ∈ I ∧ c i ∈ K := Finset.mem_filter

omit [NormedAddCommGroup X] in
theorem labels_subset : labels I c K ⊆ I := Finset.filter_subset _ _

theorem ball_subset_carrier (hi : i ∈ I) : closedBall (c i) (r i) ⊆ carrier I c r :=
  fun _ hx => mem_carrier_iff.mpr ⟨i,hi,hx⟩

variable (hr : ∀ i ∈ I, 0 ≤ r i)
include hr

theorem center_mem (hi : i ∈ I) :
    c i ∈ carrier I c r := ball_subset_carrier hi (mem_closedBall_self (hr i hi))

variable [NormedSpace ℝ X]

theorem ball_subset_component (hi : i ∈ I) :
    closedBall (c i) (r i) ⊆ connectedComponentIn (carrier I c r) (c i) :=
  (convex_closedBall (c i) (r i)).isPreconnected.subset_connectedComponentIn
    (mem_closedBall_self (hr i hi)) (ball_subset_carrier hi)

theorem component_mem (hx : x ∈ carrier I c r) :
    connectedComponentIn (carrier I c r) x ∈ components I c r := by
  obtain ⟨i,hi,hd⟩ := mem_carrier_iff.mp hx
  exact Finset.mem_image.mpr ⟨i,hi,connectedComponentIn_eq (ball_subset_component hr hi hd)⟩

theorem component_cover (hx : x ∈ carrier I c r) :
    ∃ K ∈ components I c r, x ∈ K :=
  ⟨_,component_mem hr hx,mem_connectedComponentIn hx⟩

variable (hK : K ∈ components I c r)
include hK

omit [NormedSpace ℝ X] in
theorem labels_nonempty : (labels I c K).Nonempty := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hK
  exact ⟨i,mem_labels.mpr ⟨hi,mem_connectedComponentIn (center_mem hr hi)⟩⟩

omit [NormedSpace ℝ X] in
theorem connected : IsConnected K := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hK
  exact isConnected_connectedComponentIn_iff.mpr (center_mem hr hi)

omit hr [NormedSpace ℝ X] in
theorem subset_carrier : K ⊆ carrier I c r := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hK
  exact connectedComponentIn_subset _ _

omit hr [NormedSpace ℝ X] in
theorem component_eq (hx : x ∈ K) : K = connectedComponentIn (carrier I c r) x := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hK
  exact connectedComponentIn_eq hx

omit hr [NormedSpace ℝ X] in
theorem disjoint (hL : L ∈ components I c r) (hne : K ≠ L) : Disjoint K L := by
  exact Set.disjoint_left.mpr fun _ hx hy =>
    hne ((component_eq hK hx).trans (component_eq hL hy).symm)

omit hr [NormedSpace ℝ X] in
theorem disjoint_labels (hL : L ∈ components I c r) (hne : K ≠ L) :
    Disjoint (labels I c K) (labels I c L) := by
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (disjoint hK hL hne) (mem_labels.mp hi).2 (mem_labels.mp hj).2

theorem entire_ball (hi : i ∈ I) (hx : x ∈ K) (hd : x ∈ closedBall (c i) (r i)) :
    closedBall (c i) (r i) ⊆ K := by
  rw [component_eq hK hx,←connectedComponentIn_eq (ball_subset_component hr hi hd)]
  exact ball_subset_component hr hi

theorem cover (hx : x ∈ K) :
    ∃ i ∈ labels I c K, x ∈ closedBall (c i) (r i) := by
  obtain ⟨i,hi,hd⟩ := mem_carrier_iff.mp (subset_carrier hK hx)
  exact ⟨i,mem_labels.mpr ⟨hi,entire_ball hr hK hi hx hd (mem_closedBall_self (hr i hi))⟩,hd⟩

theorem eq_union : K = ⋃ i ∈ labels I c K, closedBall (c i) (r i) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨i,hi,hd⟩ := cover hr hK hx
    exact mem_iUnion₂.mpr ⟨i,hi,hd⟩
  intro x hx
  obtain ⟨i,hi,hd⟩ := mem_iUnion₂.mp hx
  obtain ⟨hi,hc⟩ := mem_labels.mp hi
  exact entire_ball hr hK hi hc (mem_closedBall_self (hr i hi)) hd

theorem closed : IsClosed K := by
  rw [eq_union hr hK]
  exact (labels I c K).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall

theorem compact [ProperSpace X] : IsCompact K := by
  rw [eq_union hr hK]
  exact (labels I c K).isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem frontier_distance (hx : x ∈ frontier K) (hi : i ∈ I) : r i ≤ dist x (c i) := by
  by_contra! h
  have hx' := (closed hr hK).frontier_subset hx
  have hd : ball (c i) (r i) ⊆ K :=
    ball_subset_closedBall.trans (entire_ball hr hK hi hx' (mem_closedBall.mpr h.le))
  exact hx.2 (interior_maximal hd isOpen_ball (mem_ball.mpr h))

theorem frontier_outside {s : ℝ} (hx : x ∈ frontier K) (hi : i ∈ I) (hs : s < r i) :
    x ∉ closedBall (c i) s := not_le.mpr (hs.trans_le (frontier_distance hr hK hx hi))

omit hK hr [NormedSpace ℝ X] in
theorem assigned_unique (hx : x ∈ K) (hk : K ∈ components I c r)
    (hy : x ∈ L) (hl : L ∈ components I c r) : K = L :=
  (component_eq hk hx).trans (component_eq hl hy).symm

omit hK hr [NormedSpace ℝ X] in
theorem pairwise_labels (S : Finset (Set X)) (hS : S ⊆ components I c r) :
    (↑S : Set (Set X)).PairwiseDisjoint (labels I c) :=
  fun _ hx _ hy hne => disjoint_labels (hS hx) (hS hy) hne

omit hK hr [NormedSpace ℝ X] in
theorem card_bound : (components I c r).card ≤ I.card := Finset.card_image_le

end XXZ.Step70.Angles.Assignment.Discs
end
