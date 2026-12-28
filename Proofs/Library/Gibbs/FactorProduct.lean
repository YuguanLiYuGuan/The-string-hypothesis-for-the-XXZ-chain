import AnnalsGibbs.GenericResult

/-! Homogeneous expansion of the Bethe root product in Lemma 2.1.
Use mathlib4 v4.36.0 (Apache 2.0), Fintype.prod_add from
Algebra/BigOperators/Ring/Finset, Finset.card_compl from Data/Fintype/Card
and Complex.cosh_sub_sinh from Analysis/Complex/Trigonometric.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic
open Complex Finset
set_option maxHeartbeats 700000

variable {I : Type} [Fintype I] {M : ℕ}

/-- Choosing the first summand at precisely the sites of t gives the
power X^|t|. Collect all terms with the same cardinality. -/
theorem homogeneous_product (hM : Fintype.card I = M) (a b : I → ℂ) :
    ∃ q : Fin (M+1) → ℂ, ∀ X Y : ℂ,
      (∑ j : Fin (M+1), (X^j.val * Y^(M-j.val)) * q j) = ∏ i, (X * a i + Y * b i) := by
  classical
  let deg (t : Finset I) : Fin (M+1) :=
    ⟨t.card,Nat.lt_succ_of_le (t.card_le_univ.trans_eq hM)⟩
  let coeff (t : Finset I) := (∏ i ∈ t, a i) * ∏ i ∈ tᶜ, b i
  refine ⟨fun j => ∑ t : Finset I, if deg t = j then coeff t else 0, ?_⟩
  intro X Y
  rw [Fintype.prod_add (fun i => X * a i) (fun i => Y * b i)]
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_ite_eq,mem_univ,ite_true,deg,coeff,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_compl,hM]
  exact mul_mul_mul_comm _ _ _ _

/-- At X = Y = 1 every factor is exp (-vᵢ), so the coefficient vector
is nonzero even for repeated roots and for the empty product. -/
theorem factor_product (hM : Fintype.card I = M) (v : I → ℂ) :
    ∃ q : Fin (M+1) → ℂ, q ≠ 0 ∧ ∀ w : ℂ,
      (∑ j : Fin (M+1), (sinh (w/2)^j.val * cosh (w/2)^(M-j.val)) * q j) =
        ∏ i, sinh (w/2 - v i) := by
  obtain ⟨q,hq⟩ := homogeneous_product hM (fun i => cosh (v i)) (fun i => -sinh (v i))
  refine ⟨q,?_,?_⟩
  · intro hz
    have he := hq 1 1
    simp only [hz,Pi.zero_apply,mul_zero,sum_const_zero,one_mul,← sub_eq_add_neg,
      Complex.cosh_sub_sinh] at he
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.exp_ne_zero (-(v i)))) he.symm
  intro w
  rw [hq]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.sinh_sub,sub_eq_add_neg,mul_neg]

#print axioms homogeneous_product
#print axioms factor_product
end XXZ.AnnalsGibbs.Q.Generic
end
