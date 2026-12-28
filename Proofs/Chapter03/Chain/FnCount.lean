import AnnalsGibbs.TailBonds

/-! A bond labelled i joins i to i+1. We keep the union s of the sites
met so far, even when an individual commutator has smaller support.
Only bonds meeting s contribute. An outer bond adds exactly one site.
The number of outer bonds never increases, even when two intervals join.
We use Finset.card_erase_add_one and Int.card_Icc from mathlib4 v4.36.0
(leanprover-community/mathlib4, fc4f59e577fe, Apache-2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 950000
variable {N : ℕ} {a s : Finset ℤ} {T : ℤ → Physical N} {V : Physical N}

def touching (s : Finset ℤ) := s ∪ s.image (fun j => j-1)
def inner (s : Finset ℤ) := s.filter (fun j => j+1 ∈ s)
def outer (s : Finset ℤ) := touching s \ inner s
def grow (s : Finset ℤ) (i : ℤ) := insert i (insert (i+1) s)

theorem touching_iff {i : ℤ} : i ∈ touching s ↔ i ∈ s ∨ i+1 ∈ s := by
  simp only [touching,mem_union,mem_image]
  exact or_congr_right ⟨fun ⟨j,hj,e⟩ => (show i+1 = j by omega).symm ▸ hj,
    fun h => ⟨_,h,by omega⟩⟩

theorem inner_iff {i : ℤ} : i ∈ inner s ↔ i ∈ s ∧ i+1 ∈ s := mem_filter

theorem outer_iff {i : ℤ} :
    i ∈ outer s ↔ (i ∈ s ∧ i+1 ∉ s) ∨ (i ∉ s ∧ i+1 ∈ s) := by
  rw [outer,mem_sdiff,touching_iff,inner_iff]
  tauto

theorem grow_card {i : ℤ} (hi : i ∈ outer s) : (grow s i).card = s.card + 1 := by
  rcases outer_iff.mp hi with ⟨h,k⟩|⟨h,k⟩
  · rw [grow,insert_eq_of_mem (mem_insert_of_mem h),card_insert_of_notMem k]
  · rw [grow,insert_eq_of_mem k,card_insert_of_notMem h]

theorem grow_outer {i : ℤ} (hi : i ∈ outer s) :
    (outer (grow s i)).card ≤ (outer s).card := by
  let j := if i ∈ s then i+1 else i-1
  have h : outer (grow s i) ⊆ insert j ((outer s).erase i) := by
    intro k hk
    rw [mem_insert,mem_erase,outer_iff]
    rw [outer_iff] at hk
    simp only [grow,mem_insert] at hk
    rcases outer_iff.mp hi with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [show j = i+1 from ite_eq_left ha]
      grind
    · rw [show j = i-1 from ite_eq_right ha]
      grind
  exact (card_le_card h).trans ((card_insert_le _ _).trans (card_erase_add_one hi).le)

theorem outer_union (s t : Finset ℤ) :
    (outer (s ∪ t)).card ≤ (outer s).card + (outer t).card := by
  refine le_trans (card_le_card (show outer (s ∪ t) ⊆ outer s ∪ outer t from ?_))
    (card_union_le _ _)
  intro i hi
  simp only [outer_iff,mem_union] at hi ⊢
  tauto

theorem outer_interval (x y : ℤ) : (outer (Icc x y)).card ≤ 2 := by
  have hs : outer (Icc x y) ⊆ ({x-1,y} : Finset ℤ) := by
    intro i hi
    simp only [outer_iff,mem_Icc,mem_insert,mem_singleton] at hi ⊢
    omega
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

theorem intervals (m : ℕ) (f : ℕ → ℤ) (g : ℕ → ℤ) :
    let s := (range m).biUnion fun i => Icc (f i) (g i)
    s.card ≤ ∑ i ∈ range m, (g i + 1 - f i).toNat ∧ (outer s).card ≤ 2*m := by
  dsimp only
  constructor
  · simpa only [Int.card_Icc] using
      (card_biUnion_le (s := range m) (t := fun i => Icc (f i) (g i)))
  · induction m with
    | zero => simp [outer,touching]
    | succ m ih =>
      rw [range_add_one,biUnion_insert]
      exact (outer_union _ _).trans ((Nat.add_le_add (outer_interval _ _) ih).trans (by omega))

def localOn (a : Finset ℤ) (T : ℤ → Physical N) (s : Finset ℤ) (V : Physical N) :=
  ∀ i ∈ a, i ∉ touching s → Commute V (T i)

def separated (a : Finset ℤ) (T : ℤ → Physical N) :=
  ∀ i ∈ a, ∀ j ∈ a, 1 < |i-j| → Commute (T i) (T j)

theorem step {s' : Finset ℤ} {i : ℤ} (h : localOn a T s V) (hr : separated a T)
    (hi : i ∈ a) (hs : s ⊆ s') (ht : i ∈ inner s') :
    localOn a T s' (bracket T V i) := by
  intro j hj hn
  rw [touching_iff] at hn
  have hc := h j hj (fun e => hn ((touching_iff.mp e).imp (@hs _) (@hs _)))
  have hd := hr i hi j hj (by
    rw [inner_iff] at ht
    by_contra! hh
    rw [abs_le] at hh
    grind)
  exact (hc.mul_left hd).sub_left (hd.mul_left hc)

#print axioms grow_card
#print axioms grow_outer
#print axioms intervals
#print axioms step
end XXZ.AnnalsGibbs.Original.Growth
end
