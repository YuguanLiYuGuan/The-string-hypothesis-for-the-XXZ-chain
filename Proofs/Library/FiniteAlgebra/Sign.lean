import XXZ.PhaseThreeSignBlock

/-! Section 3 of step61_rank.md. First fix the j nodes in the odd
rows and vary the even rows in their complement. The corresponding
Vandermonde minors determine all coefficients in the even exponents.
Varying the j fixed nodes then determines the odd exponents as well. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Sign
open Step37
variable {n a : ℕ}

private theorem odd_minor_sum (ha : a ≤ n) (y : Fin n → ℝ)
    (hy : ∀ i, y i ≠ 0) (hd : Function.Injective (fun i => y i ^ 2))
    (c : Index n a → ℝ) (h : ∀ s : Pattern n a, ∑ q, c q * entry y s q = 0)
    (j : Fin (a+1)) (U : Sector n j.val) (S : Sector (n-j.val) (a-j.val)) :
    ∑ R : Sector n j.val, c ⟨j,R,S⟩ * minor (fun i => y i ^ 2) U R = 0 := by
  have hj : j.val ≤ n := (Nat.le_of_lt_succ j.isLt).trans ha
  have hc : U.valᶜ.card = n - j.val := by
    suffices U.valᶜ.card + j.val = n by omega
    rw [card_compl, U.property, Fintype.card_fin, Nat.sub_add_cancel hj]
  let g := U.valᶜ.orderEmbOfFin hc
  have hn (i : Fin (n-j.val)) : g i ∉ U.val :=
    mem_compl.mp (U.valᶜ.orderEmbOfFin_mem hc i)
  have hi : Function.Injective (fun i => y (g i) ^ 2) := hd.comp g.injective
  refine minor_unique _ hi (fun S => ∑ R, c ⟨j,R,S⟩ * minor (fun i => y i ^ 2) U R) ?_ S
  intro V
  have he := extract h _ (join_inj j U g.injective hn V) j
  let d := ∏ i, y (cmp_ord U i)
  have hd' : d ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hy _)
  apply mul_left_cancel₀ hd'
  rw [mul_zero, ← he, Finset.mul_sum, sum_comm]
  refine sum_congr rfl fun R _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [block_factor]
  unfold d
  ring

/-- The signed alternants are independent for nonzero nodes with pairwise
distinct squares. The cases with zero odd or zero even rows use the empty
minor, whose determinant is one. -/
theorem independent (ha : a ≤ n) (y : Fin n → ℝ)
    (hy : ∀ i, y i ≠ 0) (hd : Function.Injective (fun i => y i ^ 2)) :
    LinearIndependent ℝ (fun q : Index n a => fun s : Pattern n a => entry y s q) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h (s : Pattern n a) : ∑ q, c q * entry y s q = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc s
  rintro ⟨j,R,S⟩
  exact minor_unique _ hd (fun P => c ⟨j,P,S⟩)
    (fun U => odd_minor_sum ha y hy hd c h j U S) R

end XXZ.Step61.Fixed.Sign
