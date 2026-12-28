import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Matrix.Basis

/-! Analytic matrix families in the operator norm from scalar entries. -/

open scoped Matrix.Norms.Operator

namespace XXZ.Bethe

theorem matrix_analyticAt_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℂ → Matrix ι ι ℂ} {z : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun t => F t i j) z) : AnalyticAt ℂ F z := by
  have hf : F = ∑ i, ∑ j, fun t => F t i j • Matrix.single i j (1 : ℂ) := by
    funext t
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

end XXZ.Bethe
