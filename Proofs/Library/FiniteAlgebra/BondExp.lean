import XXZ.PhaseThreePath
import XXZ.PhaseThreeFixed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Single-bond exponential in step61_fixed.md, §3, equation (5).
On a pair of unlike spins, the sum and the difference of the two rows
give the two scalar exponentials. On equal spins the bond acts by zero. -/

noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37
variable {n : ℕ}

private theorem exp_row (A : Mat n) (f : Mat n →ₗ[ℝ] ℝ) (y : ℝ)
    (h : ∀ M : Mat n, f (A * M) = y * f M) :
    f (exp A) = Real.exp y * f 1 := by
  have hp (k : ℕ) : f (A^k) = y^k * f 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', h, ih, pow_succ' y, mul_assoc]
  have hs := (exp_series_hasSum_exp' (𝕂:=ℝ) A).map f f.continuous_of_finiteDimensional
  have hr := (exp_series_hasSum_exp' (𝕂:=ℝ) y).mul_right (f 1)
  rw [Real.exp_eq_exp_ℝ]
  simp only [Function.comp_def, map_smul, hp, smul_eq_mul, mul_assoc] at hs hr
  exact hs.unique hr

private theorem bondExp_entry (j : Fin (2*n-1)) (s t : Word n) :
    (exp (β • bondMat j (1/2) 1)) s t =
    if fo_flip s j = s then (1 : Mat n) s t else
      Real.exp (β/2) * (Real.cosh β * (1 : Mat n) s t +
        Real.sinh β * (1 : Mat n) (fo_flip s j) t) := by
  let A := β • bondMat j (1/2) 1
  by_cases hs : fo_flip s j = s
  · rw [ite_eq_left hs]
    have e := exp_row A (entryLinearMap ℝ ℝ s t) 0 (by
      intro M
      simp only [A, entryLinearMap_apply, Matrix.smul_mul, Matrix.smul_apply,
        bondMat_mul, ite_eq_left hs, smul_eq_mul, mul_zero, zero_mul])
    simpa only [entryLinearMap_apply, Real.exp_zero, one_mul] using e
  rw [ite_eq_right hs]
  have he : s ≠ fo_flip s j := Ne.symm hs
  have plus := exp_row A (entryLinearMap ℝ ℝ s t + entryLinearMap ℝ ℝ (fo_flip s j) t)
    (β/2 + β) (by
      intro M
      simp only [A, LinearMap.add_apply, entryLinearMap_apply, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul, bondMat_mul, fo_flip_twice, ite_eq_right hs, ite_eq_right he]
      ring)
  have minus := exp_row A (entryLinearMap ℝ ℝ s t - entryLinearMap ℝ ℝ (fo_flip s j) t)
    (β/2 + -β) (by
      intro M
      simp only [A, LinearMap.sub_apply, entryLinearMap_apply, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul, bondMat_mul, fo_flip_twice, ite_eq_right hs, ite_eq_right he]
      ring)
  simp only [A, LinearMap.add_apply, LinearMap.sub_apply, entryLinearMap_apply,
    Real.exp_add] at plus minus
  rw [Real.cosh_eq, Real.sinh_eq]
  linear_combination (plus + minus)/2

theorem bondExp_off (j : Fin (2*n-1)) (s t : Word n) :
    (exp (β • bondMat j (1/2) 1)) s t ≠ 0 → s = t ∨ fo_flip s j = t := by
  intro h
  by_contra! he
  rw [bondExp_entry] at h
  simp [he.1, he.2] at h

theorem bondExp_diag (j : Fin (2*n-1)) (s : Word n) :
    (exp (β • bondMat j (1/2) 1)) s s = if fo_flip s j = s then 1 else 97 / 48 := by
  rw [bondExp_entry]
  by_cases he : fo_flip s j = s
  · simp [he]
  · simp [he, weight]

end XXZ.Step61.Fixed
