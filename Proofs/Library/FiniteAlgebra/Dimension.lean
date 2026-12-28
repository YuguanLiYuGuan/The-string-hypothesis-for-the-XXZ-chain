import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Analysis.Complex.Basic

/-! A dimension comparison for the linear conditions of Step 61 §4.1.
Work over a subfield of the constants. Use the algebraic matroid from
Mathlib, so adjoining any number of algebraic roots costs no parameters. -/
noncomputable section
open AlgebraicIndependent Set
namespace XXZ.Step61.Dimension

variable {K : Subfield ℂ} {S T : Set ℂ}

def hull (K : Subfield ℂ) (S : Set ℂ) : Subfield ℂ where
  __ := (Subalgebra.algebraicClosure (Algebra.adjoin K S) ℂ).toSubring
  inv_mem' := by intro x hx; exact IsAlgebraic.inv_iff.mpr hx

theorem hull_set (K : Subfield ℂ) (S : Set ℂ) :
    ↑(hull K S) = (matroid K ℂ).closure S := matroid_closure_eq.symm

theorem subset_hull (K : Subfield ℂ) (S : Set ℂ) : S ⊆ hull K S := by
  rw [hull_set]
  exact (matroid K ℂ).subset_closure _ (subset_univ _)

theorem hull_mono (h : S ⊆ T) : hull K S ≤ hull K T := by
  change (hull K S : Set ℂ) ⊆ hull K T
  rw [hull_set,hull_set]
  exact (matroid K ℂ).closure_subset_closure h

theorem base_le (K : Subfield ℂ) (S : Set ℂ) : K ≤ hull K S := by
  intro x hx
  exact isAlgebraic_algebraMap (⟨x, (Algebra.adjoin K S).algebraMap_mem ⟨x,hx⟩⟩ :
    Algebra.adjoin K S)

theorem hull_idem (K : Subfield ℂ) (S : Set ℂ) :
    hull K (hull K S : Set ℂ) = hull K S := by
  apply SetLike.coe_injective
  rw [hull_set,hull_set,Matroid.closure_closure]

variable {ι J : Type} [Fintype ι] [Fintype J]

theorem independent {y : ι → ℂ} (hy : AlgebraicIndependent K y) (f : J → ℂ)
    (hs : S.Finite) (hc : S.ncard + Fintype.card J ≤ Fintype.card ι)
    (he : range y ⊆ hull K (S ∪ range f)) : AlgebraicIndependent K f := by
  classical
  let M := matroid K ℂ
  have hI : M.Indep (range y) := hy.to_subtype_range
  rw [hull_set] at he
  have h0 : (Fintype.card ι : ℕ∞) ≤ S.encard + M.eRk (range f) := calc
    _ = (range y).encard := by rw [hy.injective.encard_range,ENat.card_eq_coe_fintype_card]
    _ ≤ M.eRk (M.closure (S ∪ range f)) := hI.encard_le_eRk_of_subset he
    _ = M.eRk (S ∪ range f) := M.eRk_closure_eq _
    _ ≤ _ := (M.eRk_union_le_eRk_add_eRk _ _).trans (add_le_add_left (M.eRk_le_encard _) _)
  have h1 : (Fintype.card J : ℕ∞) ≤ M.eRk (range f) := by
    rw [←hs.cast_ncard_eq] at h0
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).mp
      ((show (S.ncard : ℕ∞) + Fintype.card J ≤ Fintype.card ι by exact_mod_cast hc).trans h0)
  have h2 : (Fintype.card J : ℕ∞) ≤ (Fintype.card (range f) : ℕ∞) := by
    simpa only [Set.encard,ENat.card_eq_coe_fintype_card] using h1.trans (M.eRk_le_encard _)
  have heq := ((show Fintype.card J ≤ Fintype.card (range f) by exact_mod_cast h2).antisymm
    (Fintype.card_range_le f))
  have hinj : Function.Injective f := by
    have hj := (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨rangeFactorization_surjective (f := f), heq⟩
    exact fun i j h => hj.1 (Subtype.ext h)
  have hI' : M.Indep (range f) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range _)]
    apply (M.eRk_le_encard _).antisymm
    rw [hinj.encard_range,ENat.card_eq_coe_fintype_card]
    exact h1
  exact (algebraicIndependent_subtype_range hinj).mp hI'

end XXZ.Step61.Dimension

