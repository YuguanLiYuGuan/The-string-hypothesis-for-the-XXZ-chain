import XXZ.PhaseThreeChosenNodes
import XXZ.PhaseThreeDouble

/-! Realization of the interpolation nodes by a mode word. The selected
pairs supply both signs and each of the remaining selected labels supplies
just its prescribed sign. The resulting list agrees with the order on the
physical labels up to a permutation. -/
noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Chosen
open Step33 Step34 Step37
variable {n b : ℕ}

theorem word (hb : 2*b ≤ n) (p : Pairing n) (s : Sign.Pattern n (n-2*b))
    (z : Fin b → ℝ) (hz : Function.Injective z) (hz' : ∀ i, z i ∈ unused p s) :
    ∃ w : Word n, (doubles p w).card = b ∧
      (singles p w).image (node p) = univ.image (Sign.value (y p) s) ∧
      ∃ e : Equiv.Perm (Fin n), ∀ i,
        node p (cmp_ord w (e i)) = Double.points hb (Sign.value (y p) s) z i := by
  let x := Sign.value (y p) s
  have hinj := Double.points_injective hb x (unused p s)
    (hy p s) (hyp p s) (hZp p s) (hdis p s) z hz hz'
  have hex (i : Fin n) : ∃ k, node p k = Double.points hb x z i := by
    rcases Double.indices hb i with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · obtain ⟨k,_,hk⟩ := mem_image.mp (hz' j)
      exact ⟨p (k,true), hk.trans (Double.points_plus hb x z j).symm⟩
    · obtain ⟨k,_,hk⟩ := mem_image.mp (hz' j)
      refine ⟨partner p (p (k,true)), ?_⟩
      rw [node_partner, Double.points_minus]
      exact congrArg Neg.neg hk
    · exact ⟨_, (value_node p s j).symm.trans (Double.points_single hb x z j).symm⟩
  choose u hu using hex
  have hi : Function.Injective u := fun i j he =>
    hinj ((hu i).symm.trans ((congrArg (node p) he).trans (hu j)))
  let w : Word n := ⟨univ.image u, by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]⟩
  have hw (i : Fin n) : u i ∈ w.val := mem_image_of_mem _ (mem_univ i)
  have pair (j : Fin b) : partner p (u (Double.plus hb j)) = u (Double.minus hb j) := by
    apply node_injective p
    rw [node_partner, hu, hu, Double.points_plus, Double.points_minus]
  have hs : (singles p w).image (node p) = univ.image x := by
    ext r
    constructor
    · intro hr
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
      obtain ⟨hk,hk'⟩ := (mem_singles p w k).mp hk
      obtain ⟨i,_,rfl⟩ := mem_image.mp hk
      rcases Double.indices hb i with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
      · rw [pair] at hk'
        exact (hk' (hw _)).elim
      · rw [← pair, partner_partner] at hk'
        exact (hk' (hw _)).elim
      · rw [hu, Double.points_single]
        exact mem_image_of_mem _ (mem_univ j)
    · intro hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      refine mem_image.mpr ⟨u (Double.single hb j), ?_, (hu _).trans (Double.points_single hb x z j)⟩
      refine (mem_singles _ _ _).mpr ⟨hw _, ?_⟩
      intro hm
      obtain ⟨i,_,hi⟩ := mem_image.mp hm
      have e := congrArg (node p) hi
      rw [node_partner, hu, hu, Double.points_single] at e
      rcases Double.indices hb i with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
      · rw [Double.points_plus] at e
        exact (hdis p s _ (hz' k) j).2 (by rw [e, neg_neg])
      · rw [Double.points_minus, neg_inj] at e
        exact (hdis p s _ (hz' k) j).1 e.symm
      · rw [Double.points_single] at e
        exact hyp p s k j e
  refine ⟨w, ?_, hs, ?_⟩
  · have e := congrArg Finset.card hs
    rw [card_image_of_injective _ (node_injective p), card_image_of_injective _ (hy p s),
      card_univ, Fintype.card_fin] at e
    have hh := card_decomp p w
    omega
  · choose g hg using fun i => cmp_exists_ord (hw i)
    have hg' : Function.Injective g := fun i j e => hi
      ((hg i).symm.trans ((congrArg (cmp_ord w) e).trans (hg j)))
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg'), fun i => ?_⟩
    exact (congrArg (node p) (hg i)).trans (hu i)

end XXZ.Step61.Fixed.Chosen
