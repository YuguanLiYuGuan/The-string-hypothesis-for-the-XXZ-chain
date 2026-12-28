import Mathlib

/-! The row factorization in manuscript/cusp24.md, at the real anchor.
Occupancy is recorded with multiplicity. A repeated endpoint belongs
entirely to one factor because the two factors have no common zero. -/

noncomputable section
open Polynomial
namespace XXZ.Step61.Fixed.Anchor

def G (d : ℕ) (ε : Bool) : ℂ[X] := (1-X^d) * (if ε then 1+X else 1)

def occ (O : Multiset ℂ) : ℂ[X] := (O.map (fun z => X-C z)).prod

structure Row (d : ℕ) (ε : Bool) (O : Multiset ℂ) (B : ℂ[X]) : Prop where
  pos : 0 < d
  factor : G d ε = occ O * B
  one : (1:ℂ) ∉ O
  nonzero : ∀ y ∈ O, B.eval y ≠ 0

variable {d : ℕ} {ε : Bool} {O O' : Multiset ℂ} {B B' : ℂ[X]} {y z : ℂ}

theorem monic_neg_G (hd : 0 < d) : (-G d ε).Monic := by
  rw [G,← neg_mul,neg_sub]
  apply (monic_X_pow_sub_one hd.ne').mul
  split
  · simpa [add_comm] using (monic_X_add_C (1:ℂ))
  · exact monic_one

theorem occ_roots (O : Multiset ℂ) : (occ O).roots = O :=
  roots_multiset_prod_X_sub_C _

theorem occ_monic (O : Multiset ℂ) : (occ O).Monic :=
  monic_multisetProd_X_sub_C _

theorem Row.G_ne (h : Row d ε O B) : G d ε ≠ 0 := by
  exact neg_ne_zero.mp (monic_neg_G h.pos).ne_zero

theorem Row.prod_ne (h : Row d ε O B) : occ O * B ≠ 0 := h.factor ▸ h.G_ne

theorem Row.neg_monic (h : Row d ε O B) : (-B).Monic := by
  have he := (monic_neg_G (ε := ε) h.pos).leadingCoeff
  rw [h.factor,← mul_neg,leadingCoeff_mul,(occ_monic O).leadingCoeff,one_mul] at he
  exact he

theorem Row.roots (h : Row d ε O B) : (G d ε).roots = O + B.roots := by
  rw [h.factor,roots_mul h.prod_ne,occ_roots]

theorem G_eval {z : ℂ} (hz : (G d ε).eval z = 0) : z^d = 1 ∨ z = -1 := by
  rw [G,eval_mul,eval_sub,eval_one,eval_pow,eval_X,mul_eq_zero] at hz
  rcases hz with h|h
  · exact Or.inl (sub_eq_zero.mp h).symm
  · right
    split at h <;> simp at h
    exact eq_neg_of_add_eq_zero_right h

theorem G_integral (hd : 0 < d) {z : ℂ} (hz : (G d ε).eval z = 0) :
    IsIntegral ℤ z := by
  rcases G_eval hz with h|h
  · exact IsIntegral.of_pow hd (by rw [h]; exact isIntegral_one)
  · rw [h]
    exact IsIntegral.neg isIntegral_one

theorem Row.eval_zero (h : Row d ε O B) (hy : y ∈ O) : (G d ε).eval y = 0 := by
  apply (mem_roots h.G_ne).mp
  rw [h.roots]
  exact Multiset.mem_add.mpr (Or.inl hy)

theorem Row.integral (h : Row d ε O B) (hy : y ∈ O) : IsIntegral ℤ y :=
  G_integral h.pos (h.eval_zero hy)

theorem Row.eval_integral (h : Row d ε O B) (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (B.eval z) := by
  have hl : B.leadingCoeff = -1 := by
    have he := h.neg_monic.leadingCoeff
    rwa [leadingCoeff_neg,neg_eq_iff_eq_neg] at he
  rw [(IsAlgClosed.splits B).eval_eq_prod_roots,hl]
  apply IsIntegral.mul (IsIntegral.neg isIntegral_one)
  apply IsIntegral.multiset_prod
  intro w hw
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hw
  apply hz.sub
  apply G_integral (ε := ε) h.pos
  apply (mem_roots h.G_ne).mp
  rw [h.roots]
  exact Multiset.mem_add.mpr (Or.inr hu)

theorem Row.count (h : Row d ε O B) (hy : B.eval y ≠ 0) :
    (G d ε).roots.count y = O.count y := by
  have hn : y ∉ B.roots := fun hm => hy (isRoot_of_mem_roots hm)
  rw [h.roots,Multiset.count_add,Multiset.count_eq_zero_of_notMem hn,add_zero]

theorem Row.distinguish (h : Row d ε O B) (h' : Row d ε O' B')
    (hcard : O.card = O'.card) (hne : O ≠ O') :
    ∃ y ∈ O, B'.eval y = 0 := by
  by_contra! hc
  apply hne
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr ?_) hcard.ge
  intro y
  by_cases hy : y ∈ O
  · rw [← h.count (h.nonzero y hy),h'.count (hc y hy)]
  · rw [Multiset.count_eq_zero_of_notMem hy]
    exact Nat.zero_le _

end XXZ.Step61.Fixed.Anchor
