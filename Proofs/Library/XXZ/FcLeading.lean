import XXZ.FcWronskianDegree
import Mathlib.Tactic.LinearCombination

/-! The top coefficients in the triangular recovery of T from (F). -/

noncomputable section
open Polynomial
namespace XXZ.Step37.FcWronskian

def Head (z : ℂ) (p : ℂ[X] × ℂ[X]) (d : ℕ) (a : ℂ) : Prop :=
  (X*p.1).natDegree ≤ d ∧ p.2.natDegree ≤ d ∧
    ∀ k : ℂ, k^2 - 2*z*k + 1 = 0 → k * (X*p.1).coeff d + p.2.coeff d = a*k^d

private theorem head_step {z : ℂ} {p : ℂ[X] × ℂ[X]} {d : ℕ} {a : ℂ}
    (h : Head z p d a) (c : ℂ) :
    Head z (argSum z * p.1 + p.2, C c - argProd z * p.1) (d+1) a := by
  obtain ⟨h₁, h₂, he⟩ := h
  have hs : (argSum z).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans natDegree_X_le)
      (by rw [natDegree_C]; exact Nat.zero_le 1)
  have hs1 : (argSum z).coeff 1 = 2*z := by
    rw [argSum, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_of_ne_zero one_ne_zero,
      mul_one, add_zero]
  have hp2 : (argProd z).natDegree = 2 := by
    rw [argProd, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C]
  have hp1 : (argProd z).coeff 2 = 1 := by
    rw [← hp2]
    exact ((monic_X_sub_C _).pow _).coeff_natDegree
  have ha : X*(argSum z*p.1 + p.2) = X*p.1*argSum z + X*p.2 := by ring
  have hb : X*(argProd z*p.1) = X*p.1*argProd z := by ring
  have hb' : (argProd z*p.1).natDegree ≤ d+1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [← coeff_X_mul, hb]
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le h₁ hp2.le).trans_lt (by omega))
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [ha]
    exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le h₁ hs)
      ((natDegree_mul_le_of_le natDegree_X_le h₂).trans (by omega))
  · exact (natDegree_sub_le_of_le (natDegree_C _).le hb').trans (by simp)
  · intro k hk
    have hh : (argProd z*p.1).coeff (d+1) = (X*p.1).coeff d := by
      rw [← coeff_X_mul (argProd z * p.1), hb,
        coeff_mul_add_eq_of_natDegree_le h₁ hp2.le, hp1, mul_one]
    dsimp only
    rw [ha, coeff_add, coeff_mul_add_eq_of_natDegree_le h₁ hs, hs1,
      coeff_X_mul, coeff_sub, coeff_C_of_ne_zero (Nat.succ_ne_zero _), hh, pow_succ]
    linear_combination k * he k hk - (X*p.1).coeff d * hk

theorem reduce_head (z : ℂ) (d : ℕ) (a : ℂ) (u : Fin d → ℂ) :
    Head z (reduce z d a u) d a := by
  induction d with
  | zero => simp [Head, reduce]
  | succ d ih =>
    rw [reduce]
    exact head_step (ih (fun i => u i.succ)) (u 0)

private theorem reduce_zeros (z : ℂ) (n : ℕ) (u : Fin n → ℂ)
    (h : ∀ i, u i = 0) : reduce z n 0 u = (0,0) := by
  induction n with
  | zero => simp [reduce]
  | succ n ih =>
    rw [reduce, ih _ (fun i => h i.succ)]
    simp [h]

theorem reduce_trunc (z : ℂ) (n : ℕ) (u : Fin n → ℂ) (j : Fin n)
    (h : ∀ k, j < k → u k = 0) : Head z (reduce z n 0 u) j.val (u j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j h
    · intro h0
      rw [reduce, reduce_zeros z n _ (fun i => h0 i.succ (Fin.succ_pos i))]
      simp [Head]
    · intro hi
      rw [reduce]
      exact head_step (ih (fun k => u k.succ) i (fun k hk =>
        hi k.succ (Fin.succ_lt_succ_iff.mpr hk))) (u 0)

end XXZ.Step37.FcWronskian

