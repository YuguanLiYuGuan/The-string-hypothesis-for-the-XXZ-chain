import Mathlib
import XXZ.Hermitian
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLin

open Polynomial
open scoped Polynomial ComplexConjugate
noncomputable section
namespace XXZ

theorem sector_card (L M : ℕ) : Fintype.card (Sector L M) = L.choose M := by
  simp [Sector]

def openLinear (L M : ℕ) (d : ℂ) : (Sector L M → ℂ) →ₗ[ℂ] (Sector L M → ℂ) where
  toFun := openXXZ d
  map_add' u v := by
    funext s
    unfold openXXZ
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases hop s j <;> simp [bondContribution] <;> ring
  map_smul' c v := by
    funext s
    unfold openXXZ
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases hop s j <;> simp [bondContribution] <;> ring

theorem openXXZ_affine {L M : ℕ} (d : ℂ) (v : Sector L M → ℂ) (s : Sector L M) :
    openXXZ d v s = openXXZ 0 v s + d * (openXXZ 1 v s - openXXZ 0 v s) := by
  simp only [openXXZ,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hop s j <;> simp [bondContribution] <;> ring

def matrixPencil (L M : ℕ) : Matrix (Sector L M) (Sector L M) ℂ[X] :=
  Matrix.of (fun s t => C (openXXZ 0 (Pi.single t 1) s) +
    X * C (openXXZ 1 (Pi.single t 1) s - openXXZ 0 (Pi.single t 1) s))

theorem matrixPencil_affine (L M : ℕ) (i j : Sector L M) :
    ((matrixPencil L M) i j).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact (natDegree_mul_le ..).trans (by simp)

theorem matrixPencil_eval (L M : ℕ) (d : ℂ) :
    (matrixPencil L M).map (evalRingHom d) = LinearMap.toMatrix' (openLinear L M d) := by
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply, matrixPencil, Matrix.of_apply,
    coe_evalRingHom, eval_add,eval_mul,eval_X,eval_C,eval_C]
  exact (openXXZ_affine d (Pi.single j 1) i).symm

theorem matrixPencil_mulVec (L M : ℕ) (d : ℂ) :
    ((matrixPencil L M).map (evalRingHom d)).mulVec = openXXZ (L:=L) (M:=M) d := by
  rw [matrixPencil_eval]
  exact congrArg DFunLike.coe (LinearMap.toMatrix'.symm_apply_apply (openLinear L M d))

theorem matrixPencil_hermitian (L M : ℕ) (r : ℝ) :
    ((matrixPencil L M).map (evalRingHom (r:ℂ))).IsHermitian := by
  rw [matrixPencil_eval]
  apply Matrix.IsHermitian.ext
  intro i j
  change conj (openXXZ (r:ℂ) (Pi.single i 1) j) = openXXZ (r:ℂ) (Pi.single j 1) i
  simpa [Pi.single_apply,mul_ite,ite_mul] using
    real_openXXZ_hermitian r (Pi.single i 1) (Pi.single j 1)

end XXZ
