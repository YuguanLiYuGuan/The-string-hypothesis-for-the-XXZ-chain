import XXZ.Paper93BCentreFinal
import XXZ.PhaseFourDetGramInput
import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases

/-!
# The two coordinate changes in Lemma 7.3

The output rows are the values of the variation followed by the
derivatives of its quotient by the fixed centre polynomial. Columns are
ordered by increasing degree. TauCeti's confluent Vandermonde matrix
orders the rows by node, so the permutation is kept in the proof.
-/

noncomputable section
open Finset Matrix Polynomial
namespace XXZ.Paper93B.Centre

variable {k : ℕ}

/-- Each block has k rows or columns. -/
abbrev Blocks (k : ℕ) := Fin k ⊕ Fin k

private def paired (k : ℕ) : Blocks k ≃ ((_i : Fin k) × Fin 2) where
  toFun := Sum.elim (fun i => ⟨i,0⟩) (fun i => ⟨i,1⟩)
  invFun := fun ij => if ij.2 = 0 then .inl ij.1 else .inr ij.1
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨i,j⟩; fin_cases j <;> rfl

private def rows (k : ℕ) : Blocks k ≃ Fin (∑ _ : Fin k, 2) :=
  (paired k).trans (finSigmaFinEquiv (n := fun _ : Fin k => 2))

/-- Order of monomials in the coefficient matrix. -/
def degrees (k : ℕ) : Blocks k ≃ Fin (∑ _ : Fin k, 2) :=
  finSumFinEquiv.trans (finCongr (by simp [mul_two]))

/-- The two groups of rows evaluate a polynomial and its derivative. -/
def hermite (x : Fin k → ℂ) : Matrix (Blocks k) (Blocks k) ℂ :=
  (confluentVandermonde x (fun _ => 2)).submatrix (rows k) (degrees k)

private theorem norm_reorder {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e f : ι ≃ κ) (T : Matrix κ κ ℂ) :
    ‖(T.submatrix e f).det‖ = ‖T.det‖ := by
  have h : f = e.trans (e.symm.trans f) := by ext; simp
  rw [h]
  change ‖((T.submatrix id (e.symm.trans f)).submatrix e e).det‖ = ‖T.det‖
  rw [det_submatrix_equiv_self, det_permute', norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.symm.trans f)) with h | h <;> simp [h]

/-- In the Hasse formula each pair contributes exponent 2·2 = 4.
    The first two Hasse derivatives are the ordinary ones. -/
theorem norm_hermite (x : Fin k → ℂ) :
    ‖(hermite x).det‖ = ‖(vandermonde x).det‖ ^ 4 := by
  rw [hermite, norm_reorder, det_confluentVandermonde, ← norm_pow, det_vandermonde]
  congr 1
  have h (i : Fin k) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  simp only [h, ← Finset.prod_pow, prod_filter, show 2*2 = (4:ℕ) from rfl]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp [hij]

variable {α : Type}

def variations (p : α → ℂ[X]) (k : ℕ) : Matrix (Blocks k) α ℂ :=
  Matrix.of fun j a => (p a).coeff (degrees k j).val

/-- Evaluation of an arbitrary family of coefficient variations, in the
    two row groups of the paper. -/
theorem hermite_mul (x : Fin k → ℂ) (p : α → ℂ[X])
    (hp : ∀ a, (p a).natDegree < 2*k) :
    hermite x * variations p k =
      fromRows (Matrix.of fun i a => (p a).eval (x i))
        (Matrix.of fun i a => (derivative (p a)).eval (x i)) := by
  have hd (a) : (p a).natDegree < ∑ _ : Fin k, 2 := by simpa [mul_comm] using hp a
  let m := fun _ : Fin k => 2
  let D := Matrix.of fun (j : Fin (∑ i, m i)) a => (p a).coeff j.val
  have hv : variations p k = D.submatrix (degrees k) id := rfl
  rw [hermite, hv, Matrix.submatrix_mul_equiv]
  unfold D
  rw [Matrix.confluentVandermonde_mul x (fun _ => 2) p hd]
  ext i a
  rcases i with i | i <;>
    simp [rows, paired]

/-- Keep the values and replace the derivative rows by (variation/f)'. -/
def quotientRows (x : Fin k → ℂ) (f : ℂ[X]) : Matrix (Blocks k) (Blocks k) ℂ :=
  fromBlocks 1 0 (diagonal fun i => -(derivative f).eval (x i) / (f.eval (x i))^2)
    (diagonal fun i => (f.eval (x i))⁻¹)

/-- The linear map on the output coefficient variations of §7.3. -/
def outputChange (x : Fin k → ℂ) (f : ℂ[X]) := quotientRows x f * hermite x

theorem outputChange_mul (x : Fin k → ℂ) (f : ℂ[X]) (hf : ∀ i, f.eval (x i) ≠ 0)
    (p : α → ℂ[X]) (hp : ∀ a, (p a).natDegree < 2*k) :
    outputChange x f * variations p k =
      fromRows (Matrix.of fun i a => (p a).eval (x i))
        (Matrix.of fun i a => deriv (fun t => (p a).eval t / f.eval t) (x i)) := by
  rw [outputChange, Matrix.mul_assoc, hermite_mul x p hp]
  ext i a
  rcases i with i | i
  · simp [quotientRows, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp only [quotientRows, Matrix.mul_apply, Fintype.sum_sum_type,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl, fromRows_apply_inr,
      of_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
    rw [(((p a).hasDerivAt (x i)).fun_div (f.hasDerivAt (x i)) (hf i)).deriv]
    have h := hf i
    field_simp
    ring

/-- Absolute determinant of δf ↦ (δf(xₐ), (δf/f)'(xₐ)). -/
theorem norm_outputChange (x : Fin k → ℂ) (f : ℂ[X]) :
    ‖(outputChange x f).det‖ = ‖(vandermonde x).det‖ ^ 4 / ∏ i, ‖f.eval (x i)‖ := by
  rw [outputChange, det_mul, norm_mul, norm_hermite, quotientRows, det_fromBlocks_zero₁₂,
    det_one, one_mul, det_diagonal, prod_inv_distrib, norm_inv, Complex.norm_prod,
    div_eq_mul_inv, mul_comm]

/-- With f fixed in the quotient, the output coordinates are invertible
    at distinct roots x disjoint from the nodes of f. -/
theorem outputChange_nonzero {x : Fin k → ℂ} {f : ℂ[X]}
    (hx : Function.Injective x) (hf : ∀ i, f.eval (x i) ≠ 0) :
    (outputChange x f).det ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_outputChange]
  exact div_ne_zero (pow_ne_zero 4 (norm_ne_zero_iff.mpr (det_vandermonde_ne_zero_iff.mpr hx)))
    (Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (hf i))

open XXZ.Step70.Volume

/-- The input variation of x, followed by the variation of S(xₐ).
    The lower-left block accounts for the change in evaluation points. -/
def inputChange (x : Fin k → ℂ) (S : ℂ[X]) : Matrix (Blocks k) (Blocks k) ℂ :=
  fromBlocks (differential x 1) 0 (interpolation x (fun i => -(derivative S).eval (x i)))
    (interpolation x 1)

/-- The two Vandermonde factors in the input determinant cancel. -/
theorem norm_inputChange {x : Fin k → ℂ} (hx : Function.Injective x) (S : ℂ[X]) :
    ‖(inputChange x S).det‖ = 1 := by
  rw [inputChange, det_fromBlocks_zero₁₂, norm_mul, det_pair hx]
  simp

/-- The two row identities are δP(xₐ) = −P′(xₐ)δxₐ and
    δS(xₐ) = δsₐ − S′(xₐ)δxₐ, respectively. -/
theorem eval_inputChange {x : Fin k → ℂ} (hx : Function.Injective x) (S : ℂ[X]) :
    fromBlocks (vandermonde x) 0 0 (vandermonde x) * inputChange x S =
      fromBlocks (diagonal fun i => -(derivative (Lagrange.nodal univ x)).eval (x i)) 0
        (diagonal fun i => -(derivative S).eval (x i)) 1 := by
  have h : vandermonde x * differential x 1 =
      diagonal (fun i => -(derivative (Lagrange.nodal univ x)).eval (x i)) := by
    rw [eval_diff]
    congr 1
    funext i
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
    simp
  simp only [inputChange, fromBlocks_multiply, h, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, XXZ.Step70.Volume.interpolate hx, Matrix.diagonal_one']

end XXZ.Paper93B.Centre
end
