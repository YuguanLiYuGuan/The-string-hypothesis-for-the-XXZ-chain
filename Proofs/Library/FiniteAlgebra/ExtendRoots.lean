import XXZ.PhaseThreeDouble

/-! Counting roots in the paired-node interpolation of step61_rank.md, §3.
For a variable pair (t,−t), the specialisations t = 0, ±y, ±Z are roots.
At the values ±zⱼ for the other pairs, two rows coincide with two other
rows. Each of these double roots counts at least once in addition to
the specialisations, even when the sets overlap. -/

noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed.Double

private def signed (S : Finset ℝ) : Finset ℝ := S ∪ S.image Neg.neg

private theorem card_signed {S : Finset ℝ} (h : ∀ r ∈ S, ∀ t ∈ S, r ≠ -t) :
    (signed S).card = 2*S.card := by
  have hd : Disjoint S (S.image Neg.neg) := by
    refine disjoint_left.mpr fun r hr ht => ?_
    obtain ⟨t,hts,rfl⟩ := mem_image.mp ht
    exact h _ hr t hts rfl
  rw [signed,card_union_of_disjoint hd,card_image_of_injective _ neg_injective,two_mul]

private theorem no_zero_signed {S : Finset ℝ} (h : ∀ r ∈ S, ∀ t ∈ S, r ≠ -t) :
    0 ∉ signed S := by
  have hz : (0:ℝ) ∉ S := fun a => h 0 a 0 a (neg_zero.symm)
  simp [signed,hz]

private theorem count_overlapping_roots (P : ℝ[X]) (S T : Finset ℝ)
    (hp : P ≠ 0) (hs : ∀ x ∈ S, P.eval x = 0)
    (ht : ∀ x ∈ T, (X-C x)^2 ∣ P) : S.card + T.card ≤ P.natDegree := by
  have h : S.val + T.val ≤ P.roots := by
    apply Multiset.le_iff_count.mpr
    intro x
    rw [Multiset.count_add, Multiset.count_eq_of_nodup S.nodup,
      Multiset.count_eq_of_nodup T.nodup, count_roots]
    simp only [mem_val]
    by_cases hx : x ∈ T
    · have : 2 ≤ rootMultiplicity x P := (le_rootMultiplicity_iff hp).mpr (ht x hx)
      split_ifs <;> omega
    rw [ite_eq_right hx,add_zero]
    split
    · next h => exact (rootMultiplicity_pos hp).mpr (hs x h)
    exact Nat.zero_le _
  simpa only [Multiset.card_add,card_val] using
    (Multiset.card_le_card h).trans (card_roots' P)

variable {n b : ℕ}

theorem paired_zero (hb : 2*b ≤ n) (y : Fin (n-2*b) → ℝ)
    (Z : Finset ℝ) (hy : Function.Injective y)
    (hyp : ∀ i j, y i ≠ -y j) (hZ : Z.card = 2*b)
    (hZp : ∀ r ∈ Z, ∀ t ∈ Z, r ≠ -t)
    (hdis : ∀ r ∈ Z, ∀ i, y i ≠ r ∧ y i ≠ -r)
    (z : Fin b → ℝ) (i : Fin b) (hz : Function.Injective z)
    (hzp : ∀ j k, z j ≠ -z k) (P : ℝ[X]) (hd : P.natDegree ≤ 2*n + 2*b - 2)
    (h0 : P.eval 0 = 0) (hY : ∀ k, P.eval (y k) = 0)
    (hZ' : ∀ r ∈ Z, P.eval r = 0) (hneg : ∀ t : ℝ, P.eval (-t) = -P.eval t)
    (hpair : ∀ j : Fin b, j ≠ i → (X-C (z j))^2 ∣ P ∧ (X-C (-z j))^2 ∣ P) :
    P = 0 := by
  let S := univ.image y ∪ Z
  let T := (univ.erase i).image z
  have hs : ∀ r ∈ S, ∀ t ∈ S, r ≠ -t := by
    intro r hr t ht
    rcases mem_union.mp hr with hr|hr <;> rcases mem_union.mp ht with ht|ht
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      obtain ⟨k,_,rfl⟩ := mem_image.mp ht
      exact hyp j k
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact (hdis _ ht j).2
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact fun e => (hdis _ hr j).2 (by rw [e,neg_neg])
    exact hZp _ hr _ ht
  have ht : ∀ r ∈ T, ∀ t ∈ T, r ≠ -t := by
    intro r hr t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    obtain ⟨k,_,rfl⟩ := mem_image.mp ht
    exact hzp j k
  have cs : S.card = n := by
    have e : Disjoint (univ.image y) Z := by
      refine disjoint_left.mpr fun r hr hr' => ?_
      obtain ⟨k,_,rfl⟩ := mem_image.mp hr
      exact (hdis _ hr' k).1 rfl
    unfold S
    rw [card_union_of_disjoint e,card_image_of_injective _ hy,
      card_univ,Fintype.card_fin,hZ]
    omega
  have ct : T.card = b-1 := by
    unfold T
    rw [card_image_of_injective _ hz,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have hyz (r : ℝ) (hr : r ∈ S) : P.eval r = 0 := by
    rcases mem_union.mp hr with hr|hr
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact hY j
    exact hZ' _ hr
  by_contra hp
  have h := count_overlapping_roots P (insert 0 (signed S)) (signed T) hp (by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact h0
    rcases mem_union.mp hx with hx|hx
    · exact hyz _ hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    rw [hneg,hyz _ hr,neg_zero]) (by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (hpair _ (mem_erase.mp hj).1).1
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    exact (hpair _ (mem_erase.mp hj).1).2)
  rw [card_insert_of_notMem (no_zero_signed hs),card_signed hs,card_signed ht,cs,ct] at h
  omega

end XXZ.Step61.Fixed.Double
