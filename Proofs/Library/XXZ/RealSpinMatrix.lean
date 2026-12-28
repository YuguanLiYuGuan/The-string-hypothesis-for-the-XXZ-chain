import Mathlib
import XXZ.MatrixPencil
import XXZ.Distribution

noncomputable section

open Matrix Polynomial

namespace XXZ

/-- The matrix of the open XXZ Hamiltonian at real anisotropy in the standard
spin basis, with its entries regarded as real numbers. -/
def realSpinMatrix (L M : ℕ) (x : ℝ) : Matrix (Sector L M) (Sector L M) ℝ :=
  Matrix.of fun i j => (LinearMap.toMatrix' (openLinear L M (x:ℂ)) i j).re

theorem realSpinMatrix_entry {L M : ℕ} (x : ℝ) (i j : Sector L M) :
    (realSpinMatrix L M x i j : ℂ) = LinearMap.toMatrix' (openLinear L M (x:ℂ)) i j := by
  change ((openXXZ (x:ℂ) (Pi.single j 1) i).re : ℂ) = _
  apply Complex.conj_eq_iff_re.mp
  have basis : (fun k => star ((Pi.single j 1 : Sector L M → ℂ) k)) = Pi.single j 1 := by
    funext k
    by_cases eq : k = j <;> simp [Pi.single_apply, eq, eq_comm]
  have h := openXXZ_conj (x:ℂ) (Pi.single j 1) i
  rw [basis] at h
  simpa using h.symm

theorem realSpinMatrix_symmetric (L M : ℕ) (x : ℝ) : (realSpinMatrix L M x).IsHermitian := by
  have h := matrixPencil_hermitian L M x
  rw [matrixPencil_eval] at h
  apply Matrix.IsHermitian.ext
  intro i j
  have k := congrArg Complex.re (h.apply i j)
  simpa [realSpinMatrix] using k

theorem realSpinMatrix_quadratic {L M : ℕ} (x : ℝ) (ψ : Sector L M → ℂ) :
    (∑ i, ∑ j, star (ψ i) * (realSpinMatrix L M x i j : ℂ) * ψ j) =
      ∑ i, star (ψ i) * openXXZ (x:ℂ) ψ i := by
  have action := congrFun (matrixPencil_mulVec L M (x:ℂ)) ψ
  rw [matrixPencil_eval] at action
  apply Finset.sum_congr rfl
  intro i _
  rw [← congrFun action i, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [realSpinMatrix_entry, mul_assoc]

end XXZ
