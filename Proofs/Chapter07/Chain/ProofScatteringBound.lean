import AnnalsGibbs.ClaudeTBAScatL
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! 745498f1, thermal/14o_scattering.tex:196–198. The previously
verified telescoping majorant uses rat, which need not be bounded on
the first row of a run. Recover the logarithm by Mathlib's Bernoulli
inequality one_add_mul_self_le_rpow_one_add (fc4f59e5, Apache-2.0). -/
noncomputable section
open scoped Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Plane
open Species
variable {α : ℝ} {N : ℕ∞}

theorem RU_log_bound (hL : IsLen α N) (b z : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) < N → ∀ x : ℝ,
      |RU N α b z j x| ≤ C * Real.log (1 + rat (row α j).u (row α j).v) := by
  let T := 4 * π * Real.sin (π * α) * |b| * bdC α
  let C := max 1 (Real.exp T)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
  intro j h1 h2 x
  let r := rat (row α j).u (row α j).v
  have hr : 0 ≤ r := by unfold r rat; positivity
  have hd := (hL.d_pos j h1 h2).ne'
  have hb := (abs_le.1 (lE_bd hL.pos hL.le_half b z j x)).1
  have he : lP0 α z j = (row α j).refL z := ite_eq_right hd
  have h4 := exp_neg_refL z (u_pos α j h1) (v_pos α j)
  have he' : Real.exp (-lE α b z j x) ≤ C * r := by
    calc
      _ ≤ Real.exp (T + -(row α j).refL z) := by
        apply Real.exp_le_exp.2
        rw [← he]
        unfold T
        linarith
      _ ≤ C * r := by
        rw [Real.exp_add]
        exact mul_le_mul (le_max_right _ _) h4 (Real.exp_pos _).le (zero_le_one.trans hC)
  unfold RU ellU
  rw [ite_eq_right h2.ne, sub_zero, abs_of_pos (soft_pos _)]
  have hh : 1 + Real.exp (-lE α b z j x) ≤ (1+r)^C :=
    (add_le_add_right he' 1).trans
      (one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ r) hC)
  have hlog := Real.log_le_log (by positivity) hh
  rw [Real.log_rpow (by positivity)] at hlog
  exact hlog

#print axioms RU_log_bound
end XXZ.AnnalsGibbs.TBA.Plane
end
