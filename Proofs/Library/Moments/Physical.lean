import Mathlib
import XXZ.Step34Rays
import XXZ.RealSpinMatrix

/-! The two real pencils used for the slope count arise from the physical
Hamiltonian by adding a scalar matrix and rescaling the spectral parameter.
Counting bonds in ℕ also covers the empty chain.

Excerpt of the v4.19 file: everything up to `complex_pencil`, copied verbatim. The two
lemmas on the compactified parameter (`compact_pencil`, `compact_physical`) are not ported. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step34
open Step33

def hopping (n : ℕ) : Mat n := fun i j => (Step22.H n 0 i j).re

theorem hopping_real (n : ℕ) : hopping n = realSpinMatrix (2*n) n 0 := by
  simp only [realSpinMatrix, Complex.ofReal_zero]
  rfl

theorem hopping_hermitian (n : ℕ) : (hopping n).IsHermitian := by
  rw [hopping_real]
  exact realSpinMatrix_symmetric _ _ _

theorem hopping_entry {n : ℕ} (i j : Word n) :
    (hopping n i j : ℂ) = Step22.H n 0 i j := by
  rw [hopping_real]
  simpa only [Step22.H, Complex.ofReal_zero] using realSpinMatrix_entry 0 i j

/-- The hopping parts of the two bond operators cancel in their difference.
Its diagonal coefficient can be read off on the constant vector. -/
theorem H_affine_entry {n : ℕ} (z : ℂ) (i j : Word n) :
    Step22.H n z i j = Step22.H n 0 i j +
      z * ((domainWallCount i : ℂ) - ((2*n-1 : ℕ) : ℂ)/2) * (if i = j then 1 else 0) := by
  let v : Word n → ℂ := Pi.single j 1
  let u : Word n → ℂ := fun _ => 1
  have h : openXXZ z v i - openXXZ 0 v i =
      (openXXZ z u i - openXXZ 0 u i) * v i := by
    simp only [openXXZ, ← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro b _
    cases hop i b <;> simp [bondContribution, u]
  change openXXZ z v i = openXXZ 0 v i + _
  have vi : v i = if i = j then 1 else 0 := by
    by_cases e : i = j <;> simp [v, Pi.single_apply, e, eq_comm]
  rw [← vi]
  have a := shifted_openXXZ_uniform i z
  have b := shifted_openXXZ_uniform i 0
  unfold u at h
  linear_combination h + (v i)*a - (v i)*b

theorem complex_pencil (n : ℕ) (z : ℝ) :
    (hopping n + z • W n).map Complex.ofReal =
      Step22.H n (z : ℂ) + ((((2*n-1 : ℕ) : ℂ) * (z : ℂ))/2) • 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, hopping_entry, Matrix.add_apply, H_affine_entry (z : ℂ), Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, W, Matrix.diagonal_apply]
  split_ifs <;> push_cast <;> ring

end XXZ.Step34
