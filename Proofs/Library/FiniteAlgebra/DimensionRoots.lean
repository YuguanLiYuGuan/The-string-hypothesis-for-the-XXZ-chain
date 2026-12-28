import XXZ.PhaseThreeDimension
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Group the roots of the reduced monic polynomial R by the nonzero
values of λ. Every evaluation needed at an algebraic point belongs to
the algebraic closure of this set of parameters. -/
noncomputable section
open Set Polynomial
namespace XXZ.Step61.Dimension

variable {R Z : ℂ[X]} {K : Subfield ℂ} {T : Set ℂ}

theorem algebraic_preimage (hZ : 0 < Z.natDegree) (hc : ∀ j, Z.coeff j ∈ K)
    {z : ℂ} (hz : Z.eval z ∈ hull K T) : z ∈ hull K T := by
  let A := Algebra.adjoin K (hull K T : Set ℂ)
  have hA : Z.eval z ∈ A := Algebra.subset_adjoin hz
  have hl : (Z-C (Z.eval z)) ∈ (mapRingHom (algebraMap A ℂ)).rangeS := by
    rw [mem_map_rangeS]
    intro i
    refine ⟨⟨(Z-C (Z.eval z)).coeff i,?_⟩,rfl⟩
    rw [coeff_sub,coeff_C]
    exact A.sub_mem (A.algebraMap_mem (⟨_,hc i⟩ : K))
      (by split; exact hA; exact A.zero_mem)
  obtain ⟨p,hp⟩ := hl
  change p.map (algebraMap A ℂ) = _ at hp
  rw [← hull_idem K T]
  change IsAlgebraic A z
  refine ⟨p,?_,?_⟩
  · intro h
    rw [h,Polynomial.map_zero] at hp
    have he := congrArg natDegree hp
    rw [natDegree_zero,natDegree_sub_C] at he
    exact hZ.ne he
  · rw [← eval_map_algebraMap,hp,eval_sub,eval_C,sub_self]

def groups (Z R : ℂ[X]) := Z.eval '' (R.roots.toFinset : Set ℂ) \ {0}

theorem groups_finite (Z R : ℂ[X]) : (groups Z R).Finite :=
  ((R.roots.toFinset.finite_toSet).image Z.eval).sdiff

theorem reduced_eval (hZ : 0 < Z.natDegree) (hc : ∀ j, Z.coeff j ∈ K)
    (hm : R.Monic) {u : ℂ} (hu : u ∈ K) :
    R.eval u ∈ hull K (groups Z R) := by
  rw [(IsAlgClosed.splits R).eval_eq_prod_roots_of_monic hm]
  apply multiset_prod_mem
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
  apply (hull K _).sub_mem (base_le _ _ hu)
  apply algebraic_preimage hZ hc
  by_cases hz : Z.eval x = 0
  · rw [hz];exact (hull K _).zero_mem
  exact subset_hull _ _ ⟨⟨x,Multiset.mem_toFinset.mpr hx,rfl⟩,hz⟩

theorem eval_mem (hc : ∀ j, Z.coeff j ∈ K) {u : ℂ} (hu : u ∈ K) : Z.eval u ∈ K := by
  rw [eval_eq_sum_range]
  exact K.sum_mem fun j _ => K.mul_mem (hc j) (K.pow_mem hu j)

end XXZ.Step61.Dimension

