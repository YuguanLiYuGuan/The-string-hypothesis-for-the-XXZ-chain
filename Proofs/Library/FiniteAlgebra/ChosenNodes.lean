import XXZ.PhaseThreeSignDefs
import XXZ.Step37Pairs

/-! In section 3 of step61_rank.md each signed singleton chooses one
of the two physical nodes of a mode pair. The remaining pair indices
provide the positive nodes available for double occupation. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Chosen
open Step33 Step34 Step37
variable {n a b : ℕ}

def y (p : Pairing n) (i : Fin n) : ℝ := node p (p (i,true))

def unused (p : Pairing n) (s : Sign.Pattern n a) : Finset ℝ :=
  (univ \ s.1.val).image (y p)

theorem y_ne (p : Pairing n) : ∀ i, y p i ≠ 0 := fun i => node_ne_zero p (p (i,true))

theorem y_sq_injective (p : Pairing n) : Function.Injective (fun i => y p i ^ 2) :=
  node_sq_injective p

theorem y_injective (p : Pairing n) : Function.Injective (y p) :=
  fun _ _ he => y_sq_injective p (congrArg (· ^ 2) he)

theorem value_node (p : Pairing n) (s : Sign.Pattern n a) (i : Fin a) :
    Sign.value (y p) s i = node p (p (cmp_ord s.1 i,s.2 i)) := by
  rw [Sign.value, y]
  cases s.2 i <;> simp [pair_node_true,pair_node_false]

theorem hy (p : Pairing n) (s : Sign.Pattern n a) : Function.Injective (Sign.value (y p) s) := by
  intro i j e
  rw [value_node, value_node] at e
  exact (cmp_ord s.1).injective (Prod.mk.inj (p.injective (node_injective p e))).1

theorem hyp (p : Pairing n) (s : Sign.Pattern n a) :
    ∀ i j, Sign.value (y p) s i ≠ -Sign.value (y p) s j := by
  intro i j e
  rw [value_node, value_node, ← node_partner, pair_partner_apply] at e
  have h := Prod.mk.inj (p.injective (node_injective p e))
  have hij := (cmp_ord s.1).injective h.1
  subst j
  exact (Bool.not_eq_self _).mp h.2.symm

theorem hZp (p : Pairing n) (s : Sign.Pattern n a) :
    ∀ r ∈ unused p s, ∀ t ∈ unused p s, r ≠ -t := by
  intro r hr t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  exact ne_of_gt ((neg_neg_of_pos (pair_node_true_pos p j)).trans (pair_node_true_pos p i))

theorem hdis (p : Pairing n) (s : Sign.Pattern n a) :
    ∀ r ∈ unused p s, ∀ i, Sign.value (y p) s i ≠ r ∧ Sign.value (y p) s i ≠ -r := by
  intro r hr i
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
  have hn : cmp_ord s.1 i ≠ u := fun e => (mem_sdiff.mp hu).2 (e ▸ cmp_ord_mem s.1 i)
  rw [value_node, y, ← node_partner, partner_true]
  constructor <;> intro e <;> exact hn (Prod.mk.inj (p.injective (node_injective p e))).1

theorem card (hb : 2*b ≤ n) (p : Pairing n) (s : Sign.Pattern n (n-2*b)) :
    (unused p s).card = 2*b := by
  rw [unused, card_image_of_injective _ (y_injective p), card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin, s.1.property]
  omega

theorem pattern_inj (p : Pairing n) :
    Function.Injective (fun s : Sign.Pattern n a => univ.image (Sign.value (y p) s)) := by
  rintro ⟨S,σ⟩ ⟨T,τ⟩ he
  dsimp only at he
  have h (i : Fin a) : ∃ j, cmp_ord S i = cmp_ord T j ∧ σ i = τ j := by
    have hi : Sign.value (y p) (S,σ) i ∈ univ.image (Sign.value (y p) (T,τ)) := by
      rw [← he]
      exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    rw [value_node, value_node] at hj
    exact ⟨j,Prod.mk.inj (p.injective (node_injective p hj.symm))⟩
  have e : S = T := by
    apply Subtype.ext
    refine eq_of_subset_of_card_le ?_ (by rw [S.property,T.property])
    intro i hi
    obtain ⟨k,rfl⟩ := cmp_exists_ord hi
    obtain ⟨j,hj,_⟩ := h k
    rw [hj]
    exact cmp_ord_mem T j
  subst T
  congr 1
  funext i
  obtain ⟨j,hj,he⟩ := h i
  exact he.trans (congrArg τ ((cmp_ord S).injective hj).symm)

end XXZ.Step61.Fixed.Chosen
