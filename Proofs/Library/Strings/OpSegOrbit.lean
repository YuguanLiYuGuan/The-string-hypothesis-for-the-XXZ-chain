import StringsIX.OpSegSubdivision
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! A finite block of an irrational orbit has first edges of greater
height on both sides whenever the orbit misses a maximum of the height.
The first such edges enclose a strict segment. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open Finset
open scoped Classical
set_option maxHeartbeats 1250000

/-- Shift the left endpoint to index zero, with the old origin at b. -/
def shifted (H : ℤ → ℝ) (b k : ℕ) := H ((k:ℤ)-b)

theorem first_edges {H : ℤ → ℝ} (n : ℕ) (M : ℝ)
    (hm : ∀ k : ℕ, k ≤ n → H k ≤ M)
    (hl : ∃ b : ℕ, M < H (-b : ℤ))
    (hr : ∃ c : ℕ, M < H ((n:ℤ)+c)) :
    ∃ b j : ℕ, 0 < b ∧ b+n < j ∧ Strict (shifted H b) 0 j := by
  let b := Nat.find hl
  let c := Nat.find hr
  have hb : M < H (-b : ℤ) := Nat.find_spec hl
  have hc : M < H ((n:ℤ)+c) := Nat.find_spec hr
  have h₁ : 0 < b := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.cast_zero,neg_zero] at hb
    exact hb.not_ge (by simpa using hm 0 (Nat.zero_le n))
  have h₂ : 0 < c := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.cast_zero,add_zero] at hc
    exact hc.not_ge (hm n le_rfl)
  refine ⟨b,b+n+c,h₁,by omega,by omega,?_⟩
  intro k hk hk'
  have hu : shifted H b k ≤ M := by
    unfold shifted
    by_cases h : k < b
    · rw [show (k:ℤ)-b = -((b-k:ℕ):ℤ) by omega]
      exact not_lt.mp (Nat.find_min hl (show b-k < b by omega))
    by_cases h' : k ≤ b+n
    · rw [show (k:ℤ)-b = ((k-b:ℕ):ℤ) by omega]
      exact hm _ (by omega)
    rw [show (k:ℤ)-b = (n:ℤ)+((k-b-n:ℕ):ℤ) by omega]
    exact not_lt.mp (Nat.find_min hr (show k-b-n < c by omega))
  refine ⟨hu.trans_lt ?_,hu.trans_lt ?_⟩
  · simpa [shifted] using hb
  · unfold shifted
    rw [show ((b+n+c:ℕ):ℤ)-b = (n:ℤ)+c by omega]
    exact hc

/-- Density of the positive orbit follows from compactness and integer
orbit density. For the left edge we use the same orbit with subtraction. -/
theorem rotation_edges {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] {a θ u : G} {F : G → ℝ}
    (hd : DenseRange (· • a : ℤ → G)) (hf : Continuous F)
    (hm : ∀ k : ℤ, F (θ+k • a) < F u) (n : ℕ) :
    ∃ b j : ℕ, 0 < b ∧ b+n < j ∧
      Strict (shifted (fun k : ℤ => F (θ+k • a)) b) 0 j := by
  have hd' : DenseRange (· • a : ℕ → G) := denseRange_zsmul_iff_nsmul.mp hd
  let H (k : ℤ) := F (θ+k • a)
  obtain ⟨k,_,hk⟩ := exists_max_image (range (n+1)) (fun k : ℕ => H k)
    ⟨0,mem_range.mpr (Nat.zero_lt_succ n)⟩
  refine first_edges n (H k) (fun l hl => hk l (mem_range.mpr (by omega))) ?_ ?_
  · have ho : IsOpen {x : G | H k < F (θ-x)} :=
      isOpen_lt continuous_const (hf.comp (continuous_const.sub continuous_id))
    obtain ⟨b,hb⟩ := hd'.exists_mem_open ho
      ⟨θ-u,by simpa only [Set.mem_ofPred_eq,sub_sub_cancel] using hm k⟩
    exact ⟨b,by simpa only [neg_smul,natCast_zsmul,← sub_eq_add_neg] using
      (show H k < F (θ-b • a) from hb)⟩
  · have ho : IsOpen {x : G | H k < F ((θ+n • a)+x)} :=
      isOpen_lt continuous_const (hf.comp (continuous_const.add continuous_id))
    obtain ⟨c,hc⟩ := hd'.exists_mem_open ho
      ⟨u-(θ+n • a),by
        rw [Set.mem_ofPred_eq,show θ+n • a+(u-(θ+n • a))=u by abel]
        exact hm k⟩
    exact ⟨c,by simpa only [add_smul,natCast_zsmul,add_assoc] using
      (show H k < F ((θ+n • a)+c • a) from hc)⟩

theorem irrational_edges {p a : ℝ} [Fact (0 < p)] {θ u : AddCircle p}
    {F : AddCircle p → ℝ} (ha : Irrational (a/p)) (hf : Continuous F)
    (hm : ∀ k : ℤ, F (θ+k • (a : AddCircle p)) < F u) (n : ℕ) :
    ∃ b j : ℕ, 0 < b ∧ b+n < j ∧
      Strict (shifted (fun k : ℤ => F (θ+k • (a : AddCircle p))) b) 0 j :=
  rotation_edges (AddCircle.denseRange_zsmul_coe_iff.mpr ha) hf hm n

#print axioms XXZ.StringsIX.Segment.first_edges
#print axioms XXZ.StringsIX.Segment.rotation_edges
#print axioms XXZ.StringsIX.Segment.irrational_edges
end XXZ.StringsIX.Segment
end
