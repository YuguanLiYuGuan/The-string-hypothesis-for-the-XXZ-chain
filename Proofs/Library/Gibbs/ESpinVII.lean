import AnnalsGibbs.OpEqGibbs
import AnnalsGibbs.ThermalEnergy

/-! A down spin corresponds to membership of the site in the subset.
The off-diagonal auxiliary entry therefore inserts or removes one site.
We use Matrix.single_mul_single_of_ne and Matrix.single_apply from
leanprover-community/mathlib4 v4.36.0 (Apache 2.0), Mathlib/Data/Matrix/Basis.lean. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Matrix Complex Gibbs.Bond Gibbs Product Step33.WallCount
variable {L : ℕ}

theorem E_diag (i : Fin L) :
    E L i.val false false + E L i.val true true = 1 := by
  ext x y
  rw [Matrix.add_apply, E_diagonal, E_diagonal, Matrix.one_apply]
  cases x i <;> simp

theorem E_zero (i : Fin L) (a b c d : Bool) (h : b ≠ c) :
    E L i.val a b * E L i.val c d = 0 := by
  unfold E
  rw [tensor_mul]
  ext x y
  simp only [tensor, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [h]

theorem E_lower (i : Fin L) (s t : Word L) :
    E L i.val true false (bits L s) (bits L t) = lower i s t := by
  by_cases h : i ∉ t ∧ s = insert i t
  · obtain ⟨hi,rfl⟩ := h
    simp only [lower, Matrix.of_apply, ite_eq_right hi, Pi.single_eq_same, E, tensor]
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : j = i
    · subst j
      simp [bits,hi]
    · rw [ite_eq_right (show j.val ≠ i.val from fun he => hj (Fin.ext he))]
      simp [bits,hj,Matrix.one_apply]
  have hz : lower i s t = 0 := by
    by_cases hi : i ∈ t
    · simp [lower,hi]
    · simp [lower,hi,Pi.single_apply,show s ≠ insert i t from fun he => h ⟨hi,he⟩]
  rw [hz]
  by_contra hn
  obtain ⟨hs,ht,he⟩ := E_support hn
  simp [bits] at hs ht
  apply h
  refine ⟨ht, ?_⟩
  ext j
  by_cases hj : j = i
  · subst j
    simp [hs]
  · simpa [bits,hj] using he j hj

theorem E_transpose (i : Fin L) (a b : Bool) :
    (E L i.val a b)ᵀ = E L i.val b a := by
  ext x y
  simp only [E,tensor,Matrix.transpose_apply,Matrix.of_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  split <;> simp [Matrix.single_apply,Matrix.one_apply,and_comm,eq_comm]

theorem spin_S (i : Fin L) (η u : ℂ) (a b : Bool) :
    spinMatrix (S i η u a b) =
      if a = b then sinh (u+η) • E L i.val a a + sinh u • E L i.val (!a) (!a)
      else sinh η • E L i.val b a := by
  ext x y
  obtain ⟨s,rfl⟩ := (bits L).surjective x
  obtain ⟨t,rfl⟩ := (bits L).surjective y
  rw [spinMatrix_apply]
  cases a <;> cases b
  · by_cases h : s = t
    · subst t
      by_cases hi : i ∈ s <;> simp [S,Block.full,Block.site,E_diagonal,hi,bits]
    · simp [S,Block.full,Block.site,E_diagonal,h]
  · simp [S,Block.full,Block.site,E_lower]
  · simp [S,Block.full,Block.site,← E_transpose i true false,E_lower]
  · by_cases h : s = t
    · subst t
      by_cases hi : i ∈ s <;> simp [S,Block.full,Block.site,E_diagonal,hi,bits]
    · simp [S,Block.full,Block.site,E_diagonal,h]

#print axioms E_diag
#print axioms E_zero
#print axioms spin_S
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
