import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith

/-! Step 61, fixed point proof §3. The Golden–Thompson estimate only
needs powers of two. Simultaneously induct on a real matrix and a pair
of symmetric real matrices. This bypasses triangularization. -/
noncomputable section
open Matrix
namespace XXZ.Step61
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem trSquare (X : Matrix ι ι ℝ) : (X^2).trace ≤ (Xᵀ * X).trace := by
  have h : 0 ≤ ((X-Xᵀ)ᵀ * (X-Xᵀ)).trace := by
    simp only [trace,diag_apply]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have he : (Xᵀ * Xᵀ).trace = (X * X).trace := by rw [← transpose_mul,trace_transpose]
  rw [transpose_sub,transpose_transpose,sub_mul,mul_sub,mul_sub,
    trace_sub,trace_sub,trace_sub,he,trace_mul_comm X Xᵀ] at h
  rw [sq]
  linarith

private theorem trProd (P Q : Matrix ι ι ℝ) (hP : Pᵀ = P) (hQ : Qᵀ = Q)
    (he : (Q^2).trace = (P^2).trace) : (P*Q).trace ≤ (P^2).trace := by
  have h : 0 ≤ ((P-Q)ᵀ * (P-Q)).trace := by
    simp only [trace,diag_apply]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [transpose_sub,hP,hQ,sub_mul,mul_sub,mul_sub,
    trace_sub,trace_sub,trace_sub,trace_mul_comm Q P,← sq,← sq,he] at h
  linarith

theorem trace_dyadic (k : ℕ) :
    (∀ X : Matrix ι ι ℝ, (X^(2*2^k)).trace ≤ ((Xᵀ*X)^(2^k)).trace) ∧
    (∀ A B : Matrix ι ι ℝ, Aᵀ = A → Bᵀ = B →
      ((A*B)^(2^k)).trace ≤ (A^(2^k)*B^(2^k)).trace) := by
  induction k with
  | zero => simp [trSquare]
  | succ k ih =>
    obtain ⟨hf,hg⟩ := ih
    rw [pow_succ']
    constructor
    · intro X
      let P := Xᵀ * X
      let Q := X * Xᵀ
      have hp : Pᵀ = P := by simp [P]
      have hq : Qᵀ = Q := by simp [Q]
      have h := hf (X^2)
      rw [← pow_mul,transpose_pow,sq,sq,mul_assoc,trace_mul_pow_comm,
        show Xᵀ * (X * X) * Xᵀ = P * Q by simp only [P,Q,mul_assoc]] at h
      apply h.trans
      apply (hg P Q hp hq).trans
      rw [Nat.mul_comm 2 (2^k),pow_mul]
      exact trProd _ _ (by rw [transpose_pow,hp]) (by rw [transpose_pow,hq])
        (by rw [← pow_mul,← pow_mul]; exact trace_mul_pow_comm X Xᵀ _)
    · intro A B ha hb
      apply (hf (A*B)).trans
      rw [transpose_mul,ha,hb,mul_assoc,trace_mul_pow_comm,
        show A * (A * B) * B = A^2 * B^2 by simp only [sq,mul_assoc],pow_mul A,pow_mul B]
      exact hg _ _ (by rw [transpose_pow,ha]) (by rw [transpose_pow,hb])

end XXZ.Step61

