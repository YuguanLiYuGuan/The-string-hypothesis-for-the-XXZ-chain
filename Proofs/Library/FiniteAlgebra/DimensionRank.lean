import XXZ.PhaseThreeDimensionColumns
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! The independent simple-pole and polynomial perturbations in Step 61 §4.1.
Only an infinite set of regular evaluations is used. -/
noncomputable section
open Polynomial Finset Module
namespace XXZ.Step61.Dimension

variable {ι J γ : Type} [Fintype ι] [Fintype J] {x : γ → ℂ} {v : J → ℂ} {N : ℕ}

theorem partial_poles (hu : Function.Injective v) (hv : ∀ i, v i ≠ 0)
    (hx : (Set.range x).Infinite) (hc : ∀ t i, x t ≠ v i)
    (a : J → ℂ) (P : ℂ[X]) (hz : ∀ t, ∑ i, a i * (x t / (x t-v i)) + P.eval (x t) = 0) :
    (∀ i, a i = 0) ∧ P = 0 := by
  classical
  let L (i : J) := X - C (v i)
  let G := ∏ i, L i
  let H (i : J) := ∏ j ∈ univ.erase i, L j
  have hG (i : J) : G = L i * H i := (mul_prod_erase _ L (mem_univ i)).symm
  have he : (∑ i, C (a i) * X * H i) + P * G = 0 := by
    apply eq_of_infinite_eval_eq
    apply hx.mono
    rintro _ ⟨t,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_add,eval_finsetSum,eval_mul,eval_C,eval_X,eval_zero]
    rw [←mul_zero (G.eval (x t)),←hz t,mul_add,mul_sum,mul_comm (G.eval _) (P.eval _)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hG i,eval_mul,show (L i).eval (x t)=x t-v i by simp [L]]
    field_simp [sub_ne_zero.mpr (hc t i)]
  have ha (j : J) : a j = 0 := by
    have h := congrArg (eval (v j)) he
    simp only [eval_add,eval_finsetSum,eval_mul,eval_C,eval_X,eval_zero] at h
    have h0 : G.eval (v j) = 0 := by rw [hG j];simp [L]
    rw [h0,mul_zero,add_zero,sum_eq_single_of_mem j (mem_univ _)] at h
    · have hh : (H j).eval (v j) ≠ 0 := by
        unfold H
        rw [eval_prod]
        exact prod_ne_zero_iff.mpr fun i hi => by
          simpa [L] using sub_ne_zero.mpr (hu.ne (mem_erase.mp hi).1.symm)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hh)).resolve_right (hv j)
    intro i _ hij
    have h0' : (H i).eval (v j) = 0 := by
      unfold H
      rw [eval_prod]
      exact prod_eq_zero (mem_erase.mpr ⟨hij.symm,mem_univ _⟩) (by simp [L])
    rw [h0',mul_zero]
  refine ⟨ha,?_⟩
  apply eq_of_infinite_eval_eq
  apply hx.mono
  rintro _ ⟨t,rfl⟩
  simp [ha] at hz
  exact (hz t).trans eval_zero.symm

theorem tests_independent (hu : Function.Injective v) (hv : ∀ i, v i ≠ 0)
    (hx : (Set.range x).Infinite) (hc : ∀ t i, x t ≠ v i) (N : ℕ) :
    LinearIndependent ℂ (Sum.elim (fun i t => x t / (x t-v i)) (fun i : Fin N => fun t => x t^i.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  let P : ℂ[X] := ∑ i : Fin N, C (f (.inr i)) * X^i.val
  obtain ⟨ha,hb⟩ := partial_poles hu hv hx hc (fun i => f (.inl i)) P (fun t => by
    have ht := congrFun h t
    simpa only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Fintype.sum_sum_type,
      Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply] using ht)
  rintro (i|i)
  · exact ha i
  · have ht := congrArg (fun q : ℂ[X] => q.coeff i.val) hb
    simp only [P,finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero] at ht
    simpa [Fin.val_inj] using ht

theorem tests_rank (hu : Function.Injective v) (hv : ∀ i, v i ≠ 0)
    (hx : (Set.range x).Infinite) (hc : ∀ t i, x t ≠ v i)
    {w : ι → γ → ℂ}
    (h₁ : ∀ i, (fun t => x t / (x t-v i)) ∈ Submodule.span ℂ (Set.range w))
    (h₂ : ∀ i : Fin N, (fun t => x t^i.val) ∈ Submodule.span ℂ (Set.range w)) :
    Fintype.card J + N ≤ finrank ℂ (Submodule.span ℂ (Set.range w)) := by
  classical
  have h := finrank_span_eq_card (tests_independent hu hv hx hc N)
  rw [Fintype.card_sum,Fintype.card_fin] at h
  rw [←h]
  let := Module.Finite.span_of_finite ℂ (Set.finite_range w)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact h₁ i
  | inr i => exact h₂ i

end XXZ.Step61.Dimension

