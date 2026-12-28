import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strict loss of Hellinger affinity when one event separates two block
laws. The laws here can be unnormalized prefix masses. -/
noncomputable section
namespace XXZ.StringsIX.Thermo
open Real Finset
variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {r : ℝ}
set_option maxHeartbeats 1100000

def event (a : ι → ℝ) (A : Finset ι) := ∑ i ∈ A, a i

theorem local_loss {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (p : Prop) [Decidable p] :
    2 * √(x*y) * √(X*Y) ≤ x*Y + y*X - (if p then x else 0)*Y/2 + (if p then y else 0)*X := by
  have e : √(x*y) * √(X*Y) = √(x*Y) * √(y*X) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [mul_assoc,e]
  have h1 := sq_sqrt (show 0 ≤ x*Y by positivity)
  have h2 := sq_sqrt (show 0 ≤ y*X by positivity)
  split
  · nlinarith [sq_nonneg (√(x*Y)-2*√(y*X))]
  · nlinarith [sq_nonneg (√(x*Y)-√(y*X))]

theorem affinity_loss (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (A : Finset ι) (hu : r*(∑ i, a i) ≤ event a A)
    (hv : event b A ≤ r/4*(∑ i, b i)) :
    ∑ i, √(a i*b i) ≤ (1-r/8) * √((∑ i, a i)*(∑ i, b i)) := by
  classical
  let X := ∑ i, a i
  let Y := ∑ i, b i
  have hx : 0 ≤ X := sum_nonneg fun i _ => ha i
  have hy : 0 ≤ Y := sum_nonneg fun i _ => hb i
  by_cases he : 0 < X*Y
  · have h := sum_le_sum (s:=univ) fun i _ => local_loss (ha i) (hb i) hx hy (i ∈ A)
    simp only [sum_add_distrib,sum_sub_distrib,div_eq_mul_inv,← sum_mul,← mul_sum,← sum_filter,
      filter_mem_eq_inter,univ_inter] at h
    change 2 * (∑ i, √(a i*b i)) * √(X*Y) ≤
      X*Y+Y*X-event a A*Y*(2:ℝ)⁻¹+event b A*X at h
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.2 he)).mp
    change (∑ i, √(a i*b i)) * √(X*Y) ≤ (1-r/8)*√(X*Y)*√(X*Y)
    rw [mul_assoc,Real.mul_self_sqrt he.le]
    change r*X ≤ event a A at hu
    change event b A ≤ r/4*Y at hv
    linarith only [h,mul_le_mul_of_nonneg_right hu hy,mul_le_mul_of_nonneg_right hv hx]
  · have hz := le_antisymm (le_of_not_gt he) (mul_nonneg hx hy)
    change _ ≤ (1-r/8)*√(X*Y)
    rw [hz,Real.sqrt_zero,mul_zero]
    refine sum_nonpos fun i _ => ?_
    have h : a i * b i ≤ X*Y :=
      mul_le_mul (single_le_sum (s:=univ) (fun j _ => ha j) (mem_univ i))
        (single_le_sum (s:=univ) (fun j _ => hb j) (mem_univ i)) (hb i) hx
    rw [Real.sqrt_eq_zero_of_nonpos (h.trans_eq hz)]

#print axioms affinity_loss
end XXZ.StringsIX.Thermo
end
