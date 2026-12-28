import XXZ.FcGeneric
import Mathlib.Algebra.Polynomial.Lifts

/-! Replace the low coefficients of Q by an ordered list of its roots.
The coordinates of T do not change. Every root is integral over the
algebra of the new coefficient functions, including at repeated roots. -/

noncomputable section
open Polynomial
namespace XXZ.Step37.FcWronskian

/-- From an ordered root list and the coefficients of T to the
coefficient coordinates of the pair (Q,T). -/
def rootCoord (n : ℕ) : Index n → MvPolynomial (Index n) ℂ :=
  Sum.elim
    (fun i => (∏ j : Fin n, (X - C (MvPolynomial.X (Sum.inl j : Index n) :
      MvPolynomial (Index n) ℂ))).coeff i.val)
    (fun i => MvPolynomial.X (.inr i))

theorem rootCoord_Q (n : ℕ) (w : Index n → ℂ) :
    Q n (fun i => MvPolynomial.eval w (rootCoord n i)) =
      ∏ j : Fin n, (X - C (w (.inl j))) := by
  let p := ∏ j : Fin n, (X - C (w (.inl j)))
  have hm : p.Monic := monic_prod_X_sub_C _ _
  have hd : p.natDegree = n := by
    unfold p
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  unfold Q
  ext i
  rcases lt_trichotomy i n with hi | rfl | hi
  · let k : Fin n := ⟨i,hi⟩
    rw [input_low _ _ _ k, Function.comp_apply]
    simp only [rootCoord, Sum.elim_inl, ← coeff_map, Polynomial.map_prod, Polynomial.map_sub,
      map_C, map_X, MvPolynomial.eval_X]
    rfl
  · rw [input_top]
    have hc := hm.coeff_natDegree
    rw [hd] at hc
    exact hc.symm
  · rw [input_high _ _ _ i hi, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]

theorem rootCoord_T (n : ℕ) (w : Index n → ℂ) :
    T n (fun i => MvPolynomial.eval w (rootCoord n i)) = T n w := by
  unfold T
  congr 1
  funext i
  simp [rootCoord]

/-- Each variable is integral over the image of the coordinate map.
For a root variable we use the monic polynomial whose low coefficients
are the left-hand coordinates of rootCoord. -/
theorem rootCoord_integral (n : ℕ) (i : Index n) :
    IsIntegral (WeightedMap.ring (rootCoord n))
      (MvPolynomial.X i : MvPolynomial (Index n) ℂ) := by
  let A := MvPolynomial (Index n) ℂ
  let S := WeightedMap.ring (rootCoord n)
  have hcoord (j : Index n) : rootCoord n j ∈ Set.range (algebraMap S A) :=
    ⟨⟨rootCoord n j, Algebra.subset_adjoin (Set.mem_range_self j)⟩, rfl⟩
  cases i with
  | inr i =>
    obtain ⟨s,hs⟩ := hcoord (.inr i)
    change IsIntegral S (rootCoord n (.inr i))
    rw [← hs]
    exact isIntegral_algebraMap
  | inl i =>
    let p : A[X] := ∏ j : Fin n, (X - C (MvPolynomial.X (.inl j : Index n)))
    have hm : p.Monic := monic_prod_X_sub_C _ _
    have hd : p.natDegree = n := by
      unfold p
      rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hl : p ∈ lifts (algebraMap S A) := by
      rw [lifts_iff_coeff_lifts]
      intro k
      rcases lt_trichotomy k n with hk | rfl | hk
      · exact hcoord (.inl ⟨k,hk⟩)
      · have hc := hm.coeff_natDegree
        rw [hd] at hc
        exact ⟨1, (map_one _).trans hc.symm⟩
      · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)]⟩
    obtain ⟨q,hq,_,hmq⟩ := lifts_and_natDegree_eq_and_monic hl hm
    refine ⟨q,hmq,?_⟩
    rw [eval₂_eq_eval_map, hq]
    unfold p
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])

/-- Finiteness over the output subalgebra, as required by WeightedMap.avoid. -/
theorem rootCoord_finite (n : ℕ) :
    Module.Finite (WeightedMap.ring (rootCoord n)) (MvPolynomial (Index n) ℂ) := by
  let S := WeightedMap.ring (rootCoord n)
  let V : Index n → MvPolynomial (Index n) ℂ := MvPolynomial.X
  have htop : Algebra.adjoin S (Set.range V) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_of_tower ℂ, show Algebra.adjoin ℂ (Set.range V) = ⊤ from
      MvPolynomial.adjoin_range_X, Algebra.coe_top, Algebra.adjoin_univ]
  rw [Module.finite_def, ← Algebra.top_toSubmodule, ← htop]
  refine fg_adjoin_of_finite (Set.finite_range V) ?_
  rintro _ ⟨i,rfl⟩
  exact rootCoord_integral n i

end XXZ.Step37.FcWronskian
