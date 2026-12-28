import XXZ.PhaseThreeWeightWords
import XXZ.PhaseThreeWeightWalls
import Mathlib.Data.Fintype.Powerset

/-! Step 61 fixed, §3. Record the two outside sets in two copies of
Fin n, together with the holes on the middle 3B sites. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Weight
open Step33 Step34 Step36

abbrev Side (n : ℕ) :=
  Σ k : Fin (⌊η*n⌋₊ + 1), {S : Finset (Fin n) // S.card = k.val}

abbrev Sides (n : ℕ) := Side n × Side n

theorem side_card (n : ℕ) : (Fintype.card (Side n) : ℝ) = outside n := by
  unfold Side outside
  rw [Fintype.card_sigma, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  simp

variable {n : ℕ}

noncomputable def side (f : Fin n → Fin (2*n)) (hf : Function.Injective f)
    (S : Finset (Fin (2*n))) (hc : (S.card : ℝ) ≤ η * n) : Side n :=
  let W := univ.filter fun i => f i ∈ S
  ⟨⟨W.card,Nat.lt_succ_of_le ((card_filter_le f hf S).trans (Nat.le_floor hc))⟩, W, rfl⟩

noncomputable def leftSite (i : Fin n) : Fin (2*n) := ⟨i.val, by omega⟩
noncomputable def rightSite (i : Fin n) : Fin (2*n) := ⟨n+i.val, by omega⟩
noncomputable def site (hn : 2*B n ≤ n) (i : Fin (3*B n)) : Fin (2*n) :=
  ⟨n - 2*B n + i.val, by omega⟩

noncomputable def ends (s : Kept n) : Sides n :=
  (side leftSite (fun _ _ e => Fin.ext (congrArg (@Fin.val (2*n)) e))
      (leftHoles s.val) s.property.1,
   side rightSite (fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (2*n)) e)))
      (rightParticles s.val) s.property.2)

noncomputable def middle (hn : 2*B n ≤ n) (s : Kept n) (i : Fin (3*B n)) : Bool :=
  decide (site hn i ∉ s.val.val)

noncomputable def encode (hn : 2*B n ≤ n) (s : Kept n) : Sides n × (Fin (3*B n) → Bool) :=
  (ends s, middle hn s)

theorem encode_injective (hn : 2*B n ≤ n) : Function.Injective (encode hn) := by
  intro s t h
  apply Subtype.ext
  apply Subtype.ext
  ext i
  by_cases hl : i.val < n - 2*B n
  · let j : Fin n := ⟨i.val,by omega⟩
    have he : leftSite j = i := rfl
    have e := congrArg (fun z => z.1.1.2.val) h
    have a := Finset.ext_iff.mp e j
    apply not_iff_not.mp
    simpa [encode, ends, side, he, leftHoles, hl] using a
  by_cases hr : n+B n ≤ i.val
  · let j : Fin n := ⟨i.val-n,by omega⟩
    have he : rightSite j = i := by
      apply Fin.ext
      simp only [rightSite,j]
      omega
    have e := congrArg (fun z => z.1.2.2.val) h
    have a := Finset.ext_iff.mp e j
    simpa [encode, ends, side, he, rightParticles, hr] using a
  let j : Fin (3*B n) := ⟨i.val - (n-2*B n), by omega⟩
  have he : site hn j = i := by
    apply Fin.ext
    simp only [site,j]
    omega
  have a := congrArg (fun z => z.2 j) h
  simpa [encode,middle,he] using a

theorem middle_ones_le (hn : 2*B n ≤ n) (s : Kept n) :
    ones (middle hn s) ≤ B n + ⌊η*n⌋₊ := by
  let M := (univ.filter (fun i => site hn i ∉ s.val.val)).image (site hn)
  let r (i : Fin (n-B n)) : Fin (2*n) := ⟨n+B n+i.val,by omega⟩
  let R := univ.image r
  have cm : M.card = ones (middle hn s) := by
    have h : Function.Injective (site hn) := by
      intro i j e
      exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (2*n)) e))
    unfold M ones
    rw [card_image_of_injective _ h,sum_boole]
    simp only [middle,decide_eq_true_eq,Nat.cast_id]
  have cr : R.card = n-B n := by
    have h : Function.Injective r := by
      intro i j e
      exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (2*n)) e))
    rw [show R = univ.image r from rfl,card_image_of_injective _ h,card_univ,Fintype.card_fin]
  have dis : Disjoint M R := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨k,_,e⟩ := mem_image.mp hi'
    have a := congrArg Fin.val e
    simp only [r,site] at a
    omega
  have sub : M ∪ R ⊆ s.val.valᶜ ∪ rightParticles s.val := by
    intro i hi
    rw [mem_union,mem_compl,rightParticles,mem_filter]
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact .inl (mem_filter.mp hj).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    by_cases hj : r j ∈ s.val.val
    · exact .inr ⟨hj,Nat.le_add_right _ _⟩
    exact .inl hj
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis,cm,cr,card_compl,Fintype.card_fin,s.val.property] at bound
  have hright := Nat.le_floor s.property.2
  omega

theorem middle_walls (hn : 2*B n ≤ n) (s : Kept n) :
    walls (middle hn s) = middleWallCount s := by
  let e (j : Fin (3*B n-1)) : Fin (2*n-1) := ⟨n - 2*B n + j.val, by omega⟩
  unfold walls middleWallCount
  rw [← sum_filter]
  refine sum_bij (fun j _ => e j) ?_ ?_ ?_ ?_
  · intro i _
    simp only [mem_filter,mem_univ,true_and,e]
    omega
  · intro i _ j _ h
    exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (2*n-1)) h))
  · intro i hi
    have h := (mem_filter.mp hi).2
    refine ⟨⟨i.val-(n-2*B n),by omega⟩,mem_univ _,?_⟩
    apply Fin.ext
    simp only [e]
    omega
  intro i _
  have hl : site hn ⟨i.val, by omega⟩ = left (e i) := rfl
  have hr : site hn ⟨i.val+1, by omega⟩ = right (e i) := by
    apply Fin.ext
    simp only [site,e,right]
    omega
  simp [middle,hl,hr]

end XXZ.Step61.Fixed.Weight
