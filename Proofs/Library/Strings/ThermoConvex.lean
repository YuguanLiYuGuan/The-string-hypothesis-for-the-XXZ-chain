import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Convexity of a log partition sum with arbitrary nonnegative
diagonal weights. Apply the Mathlib exponential convexity to *normalized*
weights, so no moment-generating function differentiability is needed. -/
noncomputable section
namespace XXZ.StringsIX.Thermo
open Real Finset Set
variable {ι : Type*} [Fintype ι] {w v : ι → ℝ} {F : ℝ → ℝ}
set_option maxHeartbeats 900000

theorem convex_log (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ z, ∑ i, w i * exp (z*v i - F z) = 1) :
    ConvexOn ℝ univ F := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let z := a*x+b*y
  let u := a*F x + b*F y
  have h : ∑ i, w i * exp (z*v i - u) ≤ 1 := by
    calc
      _ ≤ ∑ i, (a*(w i * exp (x*v i-F x)) + b*(w i * exp (y*v i-F y))) := by
        refine sum_le_sum fun i _ => ?_
        have h := convexOn_exp.2 (mem_univ (x*v i-F x)) (mem_univ (y*v i-F y)) ha hb hab
        simp only [smul_eq_mul] at h
        rw [show z*v i-u = a*(x*v i-F x) + b*(y*v i-F y) by dsimp [z,u];ring]
        exact (mul_le_mul_of_nonneg_left h (hw i)).trans_eq (by ring)
      _ = 1 := by rw [sum_add_distrib,← mul_sum,← mul_sum,hF,hF,mul_one,mul_one,hab]
  have : exp (F z-u) ≤ 1 := by
    refine le_trans (le_of_eq ?_) h
    conv => lhs;rw [← one_mul (exp _),← hF z,sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_assoc,←exp_add];ring_nf
  exact sub_nonpos.mp (exp_le_one_iff.mp this)

theorem support {p z : ℝ} (hc : ConvexOn ℝ univ F) (hd : HasDerivAt F p z)
    (x : ℝ) : F z - z * p ≤ F x - x * p := by
  rcases lt_trichotomy x z with h|rfl|h
  · have k := hc.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field] at k
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp k]
  · exact le_rfl
  · have k := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field] at k
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp k]

#print axioms convex_log
#print axioms support
end XXZ.StringsIX.Thermo
end
