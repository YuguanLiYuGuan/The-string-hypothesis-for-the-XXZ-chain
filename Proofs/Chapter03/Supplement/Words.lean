import FnCountIntervals

/- annals_final 3.1(ii). Adapted from local FnCountWords.norm_group
and FnCountCut.unchanged. Count only omitted words. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product NormedSpace
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 1200000
variable {N : ℕ} {a b s : Finset ℤ} {T : ℤ → Physical N} {V : Physical N}
variable {J : ℝ} {d M : ℕ}

theorem norm_deleted (hb : b ⊆ a) (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J) (n l : ℕ) :
    ‖groupSum a T n l s V - groupSum b T n l s V‖ ≤ (countWords a T n l s V : ℝ) * ((2*J)^n * ‖V‖) := by
  induction n generalizing l s V with
  | zero => cases l <;> simp [groupSum,countWords,words]
  | succ n ih =>
    have aux (t : Finset ℤ) (p : ℤ → Finset ℤ) (k : ℕ) :
        ‖(∑ i ∈ a ∩ t, groupSum a T n k (p i) (bracket T V i)) - ∑ i ∈ b ∩ t, groupSum b T n k (p i) (bracket T V i)‖ ≤
        ((∑ i ∈ a ∩ t, countWords a T n k (p i) (bracket T V i) : ℕ) : ℝ) *
          ((2*J)^(n+1) * ‖V‖) := by
      have hh : (a ∩ t).filter (· ∈ b) = b ∩ t := by
        ext i
        simp only [mem_filter,mem_inter]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hb h.1,h.2⟩,h.1⟩⟩
      rw [← hh, sum_filter, ← sum_sub_distrib, Nat.cast_sum, sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      have last : (2*J)^n * ‖bracket T V i‖ ≤ (2*J)^(n+1) * ‖V‖ := by
        rw [pow_succ,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using sum_bracket_bound (s:={i}) (T:=T) (J:=J)
          (by simpa using ht i (mem_inter.mp hi).1) V
      split
      · exact (ih k).trans (mul_le_mul_of_nonneg_left last (by positivity))
      · rw [sub_zero]
        exact (norm_group hJ ht n k).trans (mul_le_mul_of_nonneg_left last (by positivity))
    unfold groupSum countWords
    simp only [words,Nat.cast_add,add_mul,add_sub_add_comm]
    refine (norm_add_le _ _).trans (add_le_add (aux _ (fun _ => s) l) ?_)
    cases l with
    | zero => simp [delay]
    | succ l => exact aux _ (grow s) l


/-- Keep every term with both endpoints in the neighbourhood. -/
def keeps (a b s : Finset ℤ) (ℓ : ℕ) : Prop :=
  ∀ i ∈ a, (∃ x ∈ s, |i-x| ≤ (ℓ : ℤ)) → (∃ x ∈ s, |i+1-x| ≤ (ℓ : ℤ)) → i ∈ b

theorem retained (hb : b ⊆ a) {l : ℕ} (h : keeps a b s l) (n : ℕ) :
    groupSum a T n l s V = groupSum b T n l s V := by
  induction n generalizing l s V with
  | zero => simp [groupSum,words]
  | succ n ih =>
    have hi : b ∩ inner s = a ∩ inner s := by
      refine Subset.antisymm (inter_subset_inter hb (Subset.refl _)) ?_
      intro i hh
      obtain ⟨ha,ht⟩ := mem_inter.mp hh
      obtain ⟨hx,hy⟩ := inner_iff.mp ht
      exact mem_inter.mpr ⟨h i ha ⟨i,hx,by simp⟩ ⟨i+1,hy,by simp⟩,ht⟩
    simp only [groupSum,words,hi]
    congr 1
    · exact sum_congr rfl fun _ _ => ih h
    · cases l with
      | zero => rfl
      | succ l =>
        have hg (i : ℤ) (hi : i ∈ outer s) (x : ℤ) (hx : x ∈ grow s i) :
            ∃ y ∈ s, |x-y| ≤ 1 := by
          have h0 := touching_iff.mp (mem_sdiff.mp hi).1
          simp only [grow,mem_insert] at hx
          rcases hx with hx|hx|hx
          · rcases h0 with ht|ht <;> exact ⟨_,ht,by rw [abs_le]; omega⟩
          · rcases h0 with ht|ht <;> exact ⟨_,ht,by rw [abs_le]; omega⟩
          · exact ⟨_,hx,by simp⟩
        have ho : b ∩ outer s = a ∩ outer s := by
          refine Subset.antisymm (inter_subset_inter hb (Subset.refl _)) ?_
          intro i hh
          obtain ⟨ha,ht⟩ := mem_inter.mp hh
          obtain ⟨x,hx,h1⟩ := hg i ht i (by simp [grow])
          obtain ⟨y,hy,h2⟩ := hg i ht (i+1) (by simp [grow])
          exact mem_inter.mpr ⟨h i ha ⟨x,hx,by omega⟩ ⟨y,hy,by omega⟩,ht⟩
        simp only [delay,ho]
        refine sum_congr rfl fun i hh => ih ?_
        have aux (x : ℤ) (hx : ∃ z ∈ grow s i, |x-z| ≤ (l : ℤ)) :
            ∃ y ∈ s, |x-y| ≤ ((l+1:ℕ) : ℤ) := by
          obtain ⟨z,hz,he⟩ := hx
          obtain ⟨y,hy,hyz⟩ := hg i (mem_inter.mp hh).2 z hz
          rw [abs_le] at he hyz
          exact ⟨y,hy,by rw [abs_le]; omega⟩
        exact fun x hx h1 h2 => h x hx (aux _ h1) (aux _ h2)

#print axioms norm_deleted
#print axioms retained
end XXZ.AnnalsGibbs.Original.Growth
end
