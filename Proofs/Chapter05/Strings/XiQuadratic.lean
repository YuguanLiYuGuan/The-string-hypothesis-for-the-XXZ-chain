import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Lemma 5.1. At finite L the error 1-p_{ij} must be retained.
The two alternatives are uniform in all three p-values. -/
noncomputable section
namespace XXZ.StringsIX.Segment
variable {p q t x : ℂ} {δ : ℝ}

theorem split_eq (h : (p * (1-x) - 1) * (q * (1-x) - 1) = t * x) :
    p*q*x*(1-x) = (p-1)*(q-1)*(1-x) + (1-t)*x := by
  linear_combination -h

theorem bounds (hp : ‖p-1‖ ≤ δ) (hd : δ ≤ 1/2) : 1/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 := by
  have h := abs_norm_sub_norm_le p 1
  rw [norm_one,abs_le] at h
  constructor <;> linarith

theorem dichotomy (h : (p * (1-x) - 1) * (q * (1-x) - 1) = t * x)
    (hp : ‖p-1‖ ≤ δ) (hq : ‖q-1‖ ≤ δ) (ht : ‖t-1‖ ≤ δ)
    (hd : δ ≤ 1/2) : ‖x‖ ≤ 8 * δ^2 ∨ ‖1-x‖ ≤ 8*δ := by
  have hd' := (norm_nonneg _).trans hp
  have hpq : 1/4 ≤ ‖p‖*‖q‖ := by
    rw [show (1:ℝ)/4 = (1/2)*(1/2) by norm_num]
    exact mul_le_mul (bounds hp hd).1 (bounds hq hd).1 (by norm_num) (norm_nonneg _)
  have hab : ‖p-1‖*‖q-1‖ ≤ δ^2 := by
    rw [sq]
    exact mul_le_mul hp hq (norm_nonneg _) hd'
  have he := congrArg norm (split_eq h)
  have hh := he.le.trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,norm_sub_rev (1:ℂ) t] at hh
  by_cases hl : ‖1-x‖ ≤ 8*δ
  · exact Or.inr hl
  left
  have hr : 0 < ‖1-x‖ := lt_of_le_of_lt (by positivity) (lt_of_not_ge hl)
  apply le_of_mul_le_mul_right _ hr
  linarith only [hh,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpq (norm_nonneg x)) hr.le,
    mul_le_mul_of_nonneg_right hab hr.le,
    mul_le_mul_of_nonneg_right ht (norm_nonneg x),
    mul_le_mul_of_nonneg_left (lt_of_not_ge hl).le (norm_nonneg x)]

theorem side (hp : ‖p-1‖ ≤ δ) (hd : δ ≤ 1/2) (hx : ‖x‖ ≤ 8 * δ^2) :
    ‖p*(1-x)-1‖ ≤ δ + 16*δ^2 := by
  rw [show p*(1-x)-1 = (p-1)-p*x by ring]
  refine (norm_sub_le _ _).trans (add_le_add hp ?_)
  rw [norm_mul]
  linarith only [mul_le_mul (bounds hp hd).2 hx (norm_nonneg _) (by norm_num)]

#print axioms split_eq
#print axioms dichotomy
#print axioms side
end XXZ.StringsIX.Segment
end
