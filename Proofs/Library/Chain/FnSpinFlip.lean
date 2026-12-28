import InsPhysical

/-! Thermal §3.1, lines 90–95 of 745498f1. At fixed records a spin can be
flipped when neither incident bond has an event. Only the two incident
interactions and the local field change. -/
noncomputable section
open Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Step61.Site.Fusion.Spin.Pass
variable {L : ℕ}

theorem spin_amplitude_nonneg (b z Δ : ℝ) (x : Bits L)
    (B : Fin L → UnrestrictedRecord) : 0 ≤ amplitude b z Δ x x B := by
  unfold amplitude
  split
  · rename_i h
    have he : Even (count B) := by
      refine Finset.even_sum _ fun i _ => even_events ?_
      exact accept_exterior (a := L) (c := 0) h (fun _ _ => rfl) i (.inl i.isLt)
    exact mul_nonneg (he.pow_nonneg _) (Real.exp_pos _).le
  · exact le_rfl

namespace SpinVariance

def flip (i : Fin L) (x : Bits L) : Bits L :=
  fun k => if k = i then !(x k) else x k

@[simp] theorem flip_self (i : Fin L) (x : Bits L) : flip i x i = !(x i) := by
  simp [flip]

theorem flip_other {i k : Fin L} (h : k ≠ i) (x : Bits L) : flip i x k = x k := by
  simp [flip,h]

@[simp] theorem flip_flip (i : Fin L) (x : Bits L) : flip i (flip i x) = x := by
  funext k
  by_cases h : k = i <;> simp [flip,h]

theorem flip_comm (i j : Fin L) (x : Bits L) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  simp only [flip]
  split_ifs <;> rfl

variable {B : Fin L → UnrestrictedRecord} {i : Fin L} {x : Bits L}

theorem accept_flip (hi : records B i.val = vacuum ∧ records B (i.val+1) = vacuum)
    (hx : Accept x x B) : Accept (flip i x) (flip i x) B := by
  refine ⟨hx.1,fun k => ?_⟩
  by_cases h : k = i
  · subst k
    simp only [recordSite,hi.1,hi.2]
    cases flip i x i <;> simp [legal,terminal,atTime,vacuum,ofBalanced,empty,through,total]
  · simpa only [recordSite,flip_other h] using hx.2 k

def direction (i : Fin L) (x : Bits L) : ℝ := if x i then 1 else -1

theorem occupation_diff (i : Fin L) (x : Bits L) :
    (∑ k, occupation x k) - (∑ k, occupation (flip i x) k) = direction i x := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · cases h : x i <;> simp [direction,occupation,h]
  · exact fun k _ hk => by simp [occupation,flip_other hk]
  · simp

theorem number_diff (i : Fin L) (x : Bits L) :
    (Bethe.numberDown x : ℝ) - (Bethe.numberDown (flip i x) : ℝ) = direction i x := by
  simpa [occupation,Bethe.numberDown] using occupation_diff i x

theorem wall_range (hx : Accept x x B) (k : Fin L) :
    wallCost x (records B) k ∈ Icc (0:ℝ) 1 := by
  unfold wallCost
  split
  · exact interaction_range (hx.2 _).1 (hx.2 _).1
  · simp

theorem wall_flip (B : Fin L → UnrestrictedRecord) (x : Bits L) {i k : Fin L}
    (h : k ≠ i) (h' : k.val + 1 ≠ i.val) :
    wallCost (flip i x) (records B) k = wallCost x (records B) k := by
  unfold wallCost
  split
  · rename_i hk
    have hn : (⟨k.val+1,hk⟩ : Fin L) ≠ i := fun e => h' (congrArg Fin.val e)
    simp only [recordSite,flip_other h,flip_other hn]
  · rfl

end SpinVariance
end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
