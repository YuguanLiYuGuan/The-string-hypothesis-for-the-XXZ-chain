import Return
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-! Grouping a word of hops by its bonds. The order of occurrences within
each bond determines how to recover every slot from the word. We use
Fintype.orderIsoFinOfCardEq, Equiv.sigmaFiberEquiv and
List.Pairwise.eq_of_mem_iff from Mathlib v4.36.0 (Apache-2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Batch

variable {L k : ℕ}

abbrev Slot (ℓ : Fin L → ℕ) := Σ i, Fin (ℓ i)

variable {ℓ : Fin L → ℕ}

/-- The positions of consecutive occurrences of any one bond increase. -/
def Ordered (e : Fin k ≃ Slot ℓ) : Prop :=
  ∀ (i : Fin L) (j j' : Fin (ℓ i)), j < j' → e.symm ⟨i,j⟩ < e.symm ⟨i,j'⟩

abbrev Data (L k : ℕ) :=
  Σ ℓ : Fin L → ℕ, (Slot ℓ → Bool) × {e : Fin k ≃ Slot ℓ // Ordered e}

/-- Filtering the global positions by bond gives the local positions in order. -/
theorem filter_finRange {e : Fin k ≃ Slot ℓ} (he : Ordered e) (i : Fin L) :
    ((List.finRange k).filter fun j => decide ((e j).1.val + 1 = i.val + 1)) =
      List.ofFn fun j => e.symm ⟨i,j⟩ := by
  refine List.Pairwise.eq_of_mem_iff ((List.sortedLT_finRange k).pairwise.filter _)
    (List.pairwise_ofFn.mpr fun _ _ hj => he i _ _ hj) ?_
  intro a
  rw [List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
  constructor
  · rintro ⟨_,ha⟩
    have hi : (e a).1 = i := Fin.ext (Nat.add_right_cancel ha)
    subst i
    exact ⟨(e a).2,e.symm_apply_apply a⟩
  · rintro ⟨j,rfl⟩
    simp

/-- Restricting a word to bond i+1 retains precisely its times and directions. -/
theorem bondEvents_ofFn {e : Fin k ≃ Slot ℓ} (he : Ordered e)
    (σ : Slot ℓ → Bool) (t : Fin k → ℝ) (i : Fin L) :
    bondEvents (List.ofFn fun j => ((e j).1,t j,σ (e j))) (i.val + 1) =
      List.ofFn fun j => (t (e.symm ⟨i,j⟩),σ ⟨i,j⟩) := by
  rw [bondEvents, List.ofFn_eq_map, List.filter_map, List.map_map]
  simp only [Function.comp_def, filter_finRange he, List.map_ofFn, Equiv.apply_symm_apply]

def tags (x : Data L k) (j : Fin k) : Fin L × Bool :=
  ((x.2.2.val j).1,x.2.1 (x.2.2.val j))

theorem tags_injective : Function.Injective (tags (L := L) (k := k)) := by
  rintro ⟨ℓ,σ,e,he⟩ ⟨m,τ,f,hf⟩ h
  have hfirst (j : Fin k) : (e j).1 = (f j).1 := congrArg Prod.fst (congrFun h j)
  have same (i : Fin L) :
      (List.ofFn fun j => e.symm ⟨i,j⟩) = List.ofFn fun j => f.symm ⟨i,j⟩ := by
    rw [← filter_finRange he, ← filter_finRange hf]
    simp_rw [hfirst]
  have hm : ℓ = m := by
    funext i
    simpa only [List.length_ofFn] using congrArg List.length (same i)
  subst m
  have hef : e = f := by
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    rintro ⟨i,j⟩
    exact congrFun (List.ofFn_injective (same i)) j
  subst f
  have hστ : σ = τ := by
    funext x
    obtain ⟨j,rfl⟩ := e.surjective x
    exact congrArg Prod.snd (congrFun h j)
  subst τ
  rfl

theorem tags_surjective : Function.Surjective (tags (L := L) (k := k)) := by
  intro w
  let p := fun j => (w j).1
  let m : Fin L → ℕ := fun i => Fintype.card {j // p j = i}
  let b (i : Fin L) : Fin (m i) ≃o {j // p j = i} :=
    Fintype.orderIsoFinOfCardEq _ rfl
  let u : Slot m ≃ Fin k :=
    (Equiv.sigmaCongrRight fun i => (b i).toEquiv).trans (Equiv.sigmaFiberEquiv p)
  have hu : Ordered u.symm := by
    intro i j j' hj
    exact (b i).strictMono hj
  refine ⟨⟨m,fun x => (w (u x)).2,u.symm,hu⟩, ?_⟩
  funext j
  refine Prod.ext ?_ ?_
  · rfl
  · change (w (u (u.symm j))).2 = (w j).2
    rw [u.apply_symm_apply]

/-- Summing over all local lengths, directions and order-preserving
interleavings counts each word of bond labels and directions once. -/
def tagEquiv (L k : ℕ) : Data L k ≃ (Fin k → Fin L × Bool) :=
  Equiv.ofBijective tags ⟨tags_injective,tags_surjective⟩

theorem tagEquiv_apply (σ : Slot ℓ → Bool) (e : Fin k ≃ Slot ℓ) (he : Ordered e)
    (j : Fin k) :
    tagEquiv L k ⟨ℓ,σ,e,he⟩ j = ((e j).1,σ (e j)) := rfl

theorem tsum_tags {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    (F : (Fin k → Fin L × Bool) → A) :
    ∑' x : Data L k, F (tags x) = ∑' w, F w :=
  (tagEquiv L k).tsum_eq F

end XXZ.AnnalsGibbs.Original.Batch
