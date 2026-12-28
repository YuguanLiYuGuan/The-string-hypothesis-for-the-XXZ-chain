import XXZ.PhaseThreeMiddle

/-! The two crossing bonds account for at most two domain walls.
Every other wall off the middle interval has a left hole or a right
particle at one of its ends. See step61_fixed.md, §3. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36

namespace Weight

theorem card_filter_le {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (hf : Function.Injective f) (S : Finset α) :
    (univ.filter (fun j => f j ∈ S)).card ≤ S.card := by
  classical
  rw [← card_image_of_injective _ hf]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp hj).2

theorem hits {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (hf : Function.Injective f) (S : Finset α) :
    ∑ j, (if f j ∈ S then 1 else 0 : ℕ) ≤ S.card := by
  rw [sum_boole]
  exact card_filter_le f hf S

variable {n : ℕ}

theorem wall_decomp (s : Kept n) :
    domainWallCount s.val ≤ middleWallCount s +
      2 * (leftHoles s.val).card + 2 * (rightParticles s.val).card + 2 := by
  let L := leftHoles s.val
  let R := rightParticles s.val
  let T := ({n - 2 * B n,n + B n} : Finset ℕ)
  have il : Function.Injective (@left n) := fun _ _ e => Fin.ext (congrArg (@Fin.val (2*n)) e)
  have ir : Function.Injective (@right n) := by
    intro a b e
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val e))
  have it : Function.Injective (fun j : Fin (2*n-1) => j.val+1) := by
    intro a b e
    exact Fin.ext (Nat.succ.inj e)
  have ct : T.card ≤ 2 := by
    exact (card_insert_le ..).trans (by simp)
  have major := add_le_add (add_le_add (add_le_add
    (le_refl (middleWallCount s)) (add_le_add (hits left il L) (hits right ir L)))
    (add_le_add (hits left il R) (hits right ir R))) ((hits _ it T).trans ct)
  rw [← two_mul,← two_mul] at major
  refine le_trans ?_ major
  unfold middleWallCount
  simp only [← sum_add_distrib]
  change (∑ j : Fin (2*n-1), if (left j ∈ s.val.val ↔ right j ∈ s.val.val)
    then 0 else 1) ≤ _
  refine sum_le_sum fun j _ => ?_
  by_cases h : left j ∈ s.val.val ↔ right j ∈ s.val.val
  · rw [ite_eq_left h]
    exact Nat.zero_le _
  rw [ite_eq_right h]
  by_cases hm : n - 2 * B n ≤ j.val ∧ j.val + 1 < n + B n
  · rw [ite_eq_left hm]
    omega
  by_cases ht : j.val+1 ∈ T
  · rw [ite_eq_left ht]
    omega
  simp only [T,mem_insert,mem_singleton] at ht
  have hpos : j.val+1 < n-2*B n ∨ n+B n ≤ j.val := by omega
  have hl : (left j ∈ L ↔ left j ∉ s.val.val ∧ j.val < n-2*B n) := by
    simp only [L,leftHoles,mem_filter,mem_compl,left]
  have hl' : (right j ∈ L ↔ right j ∉ s.val.val ∧ j.val + 1 < n-2*B n) := by
    simp only [L,leftHoles,mem_filter,mem_compl,right]
  have hr : (left j ∈ R ↔ left j ∈ s.val.val ∧ n+B n ≤ j.val) := by
    simp only [R,rightParticles,mem_filter,left]
  have hr' : (right j ∈ R ↔ right j ∈ s.val.val ∧ n+B n ≤ j.val+1) := by
    simp only [R,rightParticles,mem_filter,right]
  rcases hpos with hp|hp
  · have he : left j ∈ L ∨ right j ∈ L := by
      rw [hl,hl']
      exact or_iff_not_imp_left.mpr fun ha => ⟨fun hb =>
        h (iff_of_true (by by_contra e; exact ha ⟨e,by omega⟩) hb),hp⟩
    rcases he with e|e <;> rw [ite_eq_left e] <;> omega
  · have he : left j ∈ R ∨ right j ∈ R := by
      rw [hr,hr']
      exact or_iff_not_imp_left.mpr fun ha => ⟨by
        by_contra e
        exact h (iff_of_false (fun hx => ha ⟨hx,hp⟩) e),by omega⟩
    rcases he with e|e <;> rw [ite_eq_left e] <;> omega

end Weight

theorem domainWallCount_le_middle {n : ℕ} (s : Kept n) :
    (domainWallCount s.val : ℝ) ≤ middleWallCount s + 4 * η * n + 2 := by
  have ha : (domainWallCount s.val : ℝ) ≤ middleWallCount s +
      2 * (leftHoles s.val).card + 2 * (rightParticles s.val).card + 2 := by
    exact_mod_cast Weight.wall_decomp s
  linarith [s.property.1,s.property.2]

end XXZ.Step61.Fixed
