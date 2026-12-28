import XXZ.PhaseThreeDirectFree

/-! Step 60, free point §1, equation (2). Compute the vacuum factor
from the auxiliary row of the one-particle matrix and clear the
single-mode denominators. The polynomial identity also holds at the
exceptional spectral parameters used in (8). -/
noncomputable section
open Polynomial Finset Matrix
namespace XXZ.Step60.Free
open Step33 Step34 Step36 Step37 Step61.Fixed Step61.Fixed.OddPower

variable {L n : ℕ}

private theorem partial_row (t c : ℝ) (m : ℕ) (hm : m ≤ L) (r : Fin (L+1)) :
    op_part t c m hm 0 r =
      if r.val < m then c*t^r.val else if r.val = m then t^m else 0 := by
  induction m generalizing r with
  | zero =>
    rw [op_part_zero, Matrix.one_apply]
    by_cases h : r = 0
    · subst r; simp
    · have hr : r.val ≠ 0 := fun e => h (Fin.ext e)
      simp [Ne.symm h,hr]
  | succ m ih =>
    let j : Fin L := ⟨m,hm⟩
    have hm' : m ≤ L := Nat.le_of_succ_le hm
    have he : op_part t c (m+1) hm 0 r =
        (C1 t c j *ᵥ (op_part t c m hm' 0)) r := by
      rw [op_part_succ]
      change (op_part t c m hm' * C1 t c j) 0 r = _
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun i _ => ?_
      have h : C1 t c j i r = C1 t c j r i :=
        congrArg (fun A => A r i) (op_C1_transpose t c j)
      rw [h,mul_comm]
    rw [he]
    by_cases hl : r = j.castSucc
    · subst r
      rw [op_C1_mulVec_castSucc, ih, ih]
      simp [j]
    by_cases hr : r = j.succ
    · subst r
      rw [op_C1_mulVec_succ, ih, ih]
      simp [j,pow_succ,mul_comm]
    rw [op_C1_mulVec_of_ne _ _ _ _ _ hl hr, ih]
    have h₀ : r.val ≠ m := fun e => hl (Fin.ext e)
    have h₁ : r.val ≠ m+1 := fun e => hr (Fin.ext e)
    split_ifs <;> first | rfl | omega

private theorem vacuum_scalar (t c : ℝ) (hc : c*c = 1+t*t) :
    1 + V1 (L := L) t c 0 0 = 2 * ∑ k ∈ range (L+1), (t^2)^k := by
  have h (r : Fin (L+1)) : G1 t c 0 r =
      if r.val < L then c*t^r.val else if r.val = L then t^L else 0 :=
    partial_row t c L le_rfl r
  rw [V1,Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.transpose_apply,h,Fin.val_castSucc,Fin.val_last,
    Fin.isLt,ite_true,lt_self_iff_false,ite_false]
  have e (i : ℕ) : c * t^i * (c * t^i) = (t^2)^i + (t^2)^(i+1) := by
    rw [pow_succ (t^2), ← pow_mul, Nat.mul_comm 2 i, pow_mul]
    linear_combination (t^i)^2 * hc
  simp only [e,Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => (t^2)^i),
    Fin.sum_univ_eq_sum_range (fun i => (t^2)^(i+1))]
  have he := Finset.sum_range_succ' (fun i => (t^2)^i) L
  have he' := Finset.sum_range_succ (fun i => (t^2)^i) L
  simp only [pow_zero] at he
  rw [show t^L*t^L = (t^2)^L by rw [← pow_add, ←pow_mul, two_mul]]
  linarith

def vacuum (n : ℕ) : ℝ[X] := C 2 * ∑ k ∈ range (2*n+1), (X^2)^k

theorem vacuum_eval (n : ℕ) (t : ℝ) : (vacuum n).eval t = scalarAt n t := by
  have hc : Real.sqrt (1+t*t) * Real.sqrt (1+t*t) = 1+t*t :=
    Real.mul_self_sqrt (by nlinarith [sq_nonneg t])
  rw [scalarAt,vacuum_scalar t _ hc]
  simp only [vacuum,eval_mul,eval_C,eval_finsetSum,eval_pow,eval_X]

theorem vacuum_factor (n : ℕ) :
    vacuum n * (X^2-1) = C 2 * ((X^2)^(2*n+1)-1) := by
  rw [vacuum,mul_assoc,geom_sum_mul]

theorem freeEigen_factor (p : Pairing n) (w : Word n) :
    freeEigen p w * denominator p w = vacuum n * numerator p w := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_univ.mono fun t _ => ?_
  simp only [Set.mem_ofPred_eq,eval_mul,vacuum_eval,freeEigen_eval,mul_assoc]
  apply congrArg (scalarAt n t * ·)
  simp only [denominator,numerator,eval_prod,eval_sub,eval_add,eval_C,eval_mul,
    eval_pow,eval_X,eval_one, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  have hs : 0 < 1+t^2 := by positivity
  have hd := (one_sub_sOf_mul_pos t _ (node_abs_lt p a)).ne'
  unfold mu
  rw [div_mul_eq_mul_div, div_eq_iff hd]
  unfold sOf
  field_simp

end XXZ.Step60.Free
