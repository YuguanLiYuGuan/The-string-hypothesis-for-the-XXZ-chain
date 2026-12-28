import Mathlib
import XXZ.Step37Defs

/-! Step 37. A block determinant.

The rows are polynomials: first `P s` (`s : Fin k`), then `R * X ^ (2 * ee i)`, then
`R * X ^ (2 * eo i + 1)` (`i : Fin b`). The columns are evaluation points: first `u s`, then
`y j`, then `- y j`. The polynomial `R` vanishes at the points `u s`, so that the matrix is block
triangular; the lower right block splits, after the first group of columns is subtracted from the
second, into an even and an odd generalized Vandermonde determinant in the squares `y j ^ 2`.

* `blk_det_fromBlocks_same_neg`: `det [[E, E], [O, -O]] = (-2) ^ card * det E * det O`.
* `blk_det_lower`: the lower right block.
* `block_det`: the full determinant. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37

/-- Subtracting the first group of columns from the second:
`det [[E, E], [O, -O]] = (-2) ^ card * det E * det O`. -/
theorem blk_det_fromBlocks_same_neg {m : Type*} [Fintype m] [DecidableEq m]
    {S : Type*} [CommRing S] (E O : Matrix m m S) :
    (Matrix.fromBlocks E E O (-O)).det = (-2) ^ Fintype.card m * E.det * O.det := by
  have hU : (Matrix.fromBlocks (1 : Matrix m m S) (-1 : Matrix m m S) (0 : Matrix m m S)
      (1 : Matrix m m S)).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hmul : Matrix.fromBlocks E E O (-O)
        * Matrix.fromBlocks (1 : Matrix m m S) (-1 : Matrix m m S) (0 : Matrix m m S)
            (1 : Matrix m m S)
      = Matrix.fromBlocks E 0 O ((-2 : S) • O) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_one, Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_neg, Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.mul_one, Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_neg, Matrix.mul_one, Matrix.mul_one, neg_smul, two_smul, neg_add]
  calc (Matrix.fromBlocks E E O (-O)).det
      = (Matrix.fromBlocks E E O (-O)).det
          * (Matrix.fromBlocks (1 : Matrix m m S) (-1 : Matrix m m S) (0 : Matrix m m S)
              (1 : Matrix m m S)).det := by rw [hU, mul_one]
    _ = (Matrix.fromBlocks E 0 O ((-2 : S) • O)).det := by rw [← Matrix.det_mul, hmul]
    _ = (-2) ^ Fintype.card m * E.det * O.det := by
        rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul]
        ring

/-- The lower right block of `block_det`: rows `R * X ^ (2 * ee i)` and `R * X ^ (2 * eo i + 1)`,
columns `y j` and `- y j`. -/
theorem blk_det_lower (b : ℕ) (y : Fin b → ℝ) (R : ℝ[X]) (ee eo : Fin b → ℕ) :
    (Matrix.of fun (r c : Fin b ⊕ Fin b) =>
        (Sum.elim (fun i => R * X ^ (2 * ee i)) (fun i => R * X ^ (2 * eo i + 1)) r).eval
          (Sum.elim y (fun j => - y j) c)).det
      = (∏ j, (R.eval (y j) * R.eval (- y j))) * (-2) ^ b * (∏ j, y j)
        * (Matrix.of fun i j : Fin b => (y j ^ 2) ^ ee i).det
        * (Matrix.of fun i j : Fin b => (y j ^ 2) ^ eo i).det := by
  have h1 : (Matrix.of fun (r c : Fin b ⊕ Fin b) =>
        (Sum.elim (fun i => R * X ^ (2 * ee i)) (fun i => R * X ^ (2 * eo i + 1)) r).eval
          (Sum.elim y (fun j => - y j) c))
      = Matrix.of fun (r c : Fin b ⊕ Fin b) =>
          Sum.elim (fun j => R.eval (y j)) (fun j => R.eval (- y j)) c *
            Matrix.fromBlocks (Matrix.of fun i j : Fin b => (y j ^ 2) ^ ee i)
              (Matrix.of fun i j : Fin b => (y j ^ 2) ^ ee i)
              (Matrix.of fun i j : Fin b => y j * (y j ^ 2) ^ eo i)
              (-(Matrix.of fun i j : Fin b => y j * (y j ^ 2) ^ eo i)) r c := by
    ext r c
    rcases r with i | i <;> rcases c with j | j
    · show (R * X ^ (2 * ee i)).eval (y j) = R.eval (y j) * (y j ^ 2) ^ ee i
      rw [eval_mul, eval_pow, eval_X, pow_mul]
    · show (R * X ^ (2 * ee i)).eval (- y j) = R.eval (- y j) * (y j ^ 2) ^ ee i
      rw [eval_mul, eval_pow, eval_X, pow_mul, neg_sq]
    · show (R * X ^ (2 * eo i + 1)).eval (y j) = R.eval (y j) * (y j * (y j ^ 2) ^ eo i)
      rw [eval_mul, eval_pow, eval_X, pow_succ, pow_mul]
      ring
    · show (R * X ^ (2 * eo i + 1)).eval (- y j) = R.eval (- y j) * (-(y j * (y j ^ 2) ^ eo i))
      rw [eval_mul, eval_pow, eval_X, pow_succ, pow_mul, neg_sq]
      ring
  have h2 : (Matrix.of fun i j : Fin b => y j * (y j ^ 2) ^ eo i).det
      = (∏ j, y j) * (Matrix.of fun i j : Fin b => (y j ^ 2) ^ eo i).det := by
    have h := Matrix.det_mul_row y (Matrix.of fun i j : Fin b => (y j ^ 2) ^ eo i)
    exact h
  have h3 : (∏ c : Fin b ⊕ Fin b, Sum.elim (fun j => R.eval (y j)) (fun j => R.eval (- y j)) c)
      = ∏ j, (R.eval (y j) * R.eval (- y j)) := by
    rw [Fintype.prod_sumElim, Finset.prod_mul_distrib]
  rw [h1, Matrix.det_mul_row, blk_det_fromBlocks_same_neg, h2, h3, Fintype.card_fin]
  ring

/-- The block determinant. Rows: the polynomials `P s`, then `R * X ^ (2 * ee i)`, then
`R * X ^ (2 * eo i + 1)`. Columns: the points `u s`, then `y j`, then `- y j`. The polynomial `R`
vanishes at the points `u s`. -/
theorem block_det (k b : ℕ) (u : Fin k → ℝ) (y : Fin b → ℝ) (R : ℝ[X]) (hR : ∀ s, R.eval (u s) = 0)
    (P : Fin k → ℝ[X]) (ee eo : Fin b → ℕ) :
    (Matrix.of fun (r c : Fin k ⊕ (Fin b ⊕ Fin b)) =>
        (Sum.elim P (Sum.elim (fun i => R * X ^ (2 * ee i)) (fun i => R * X ^ (2 * eo i + 1))) r).eval
          (Sum.elim u (Sum.elim y (fun j => - y j)) c)).det
      = (Matrix.of fun s s' : Fin k => (P s).eval (u s')).det
        * (∏ j, (R.eval (y j) * R.eval (- y j)))
        * (-2) ^ b * (∏ j, y j)
        * (Matrix.of fun i j : Fin b => (y j ^ 2) ^ ee i).det
        * (Matrix.of fun i j : Fin b => (y j ^ 2) ^ eo i).det := by
  have h1 : (Matrix.of fun (r c : Fin k ⊕ (Fin b ⊕ Fin b)) =>
        (Sum.elim P (Sum.elim (fun i => R * X ^ (2 * ee i)) (fun i => R * X ^ (2 * eo i + 1))) r).eval
          (Sum.elim u (Sum.elim y (fun j => - y j)) c))
      = Matrix.fromBlocks (Matrix.of fun s s' : Fin k => (P s).eval (u s'))
          (Matrix.of fun (s : Fin k) (c : Fin b ⊕ Fin b) =>
            (P s).eval (Sum.elim y (fun j => - y j) c))
          0
          (Matrix.of fun (r c : Fin b ⊕ Fin b) =>
            (Sum.elim (fun i => R * X ^ (2 * ee i)) (fun i => R * X ^ (2 * eo i + 1)) r).eval
              (Sum.elim y (fun j => - y j) c)) := by
    ext r c
    rcases r with s | r <;> rcases c with s' | c
    · rfl
    · rfl
    · rcases r with i | i
      · show (R * X ^ (2 * ee i)).eval (u s') = 0
        rw [eval_mul, hR, zero_mul]
      · show (R * X ^ (2 * eo i + 1)).eval (u s') = 0
        rw [eval_mul, hR, zero_mul]
    · rfl
  rw [h1, Matrix.det_fromBlocks_zero₂₁, blk_det_lower]
  ring

end XXZ.Step37
