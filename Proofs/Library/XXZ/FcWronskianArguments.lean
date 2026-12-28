import XXZ.FcWronskianDegree
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-! The two shifted arguments and the evaluations at Baxter roots in
the finite transfer algebra section, equations (F) and the following
two evaluations. -/

noncomputable section
open Polynomial Complex
namespace XXZ.Step37.FcWronskian

def s (v : ℂ) := sinh v ^ 2

private theorem cosh_half (η : ℂ) : cosh η = cosh (η/2)^2 + sinh (η/2)^2 :=
  (congrArg cosh (show η = 2*(η/2) by ring)).trans (cosh_two_mul _)

theorem argSum_eval (v η : ℂ) :
    (argSum (cosh η)).eval (s v) = s (v+η/2) + s (v-η/2) := by
  simp only [argSum, eval_mul, eval_add, eval_C, eval_X, s, cosh_half η, sinh_add, sinh_sub]
  linear_combination
    -2 * sinh (η/2)^2 * (cosh_sq_sub_sinh_sq v) + (cosh_sq_sub_sinh_sq (η/2))

theorem argProd_eval (v η : ℂ) :
    (argProd (cosh η)).eval (s v) = s (v+η/2) * s (v-η/2) := by
  have aux : sinh v^2 - (cosh η - 1)/2 = sinh (v+η/2) * sinh (v-η/2) := by
    rw [sinh_add, sinh_sub, cosh_half η]
    linear_combination
      sinh (η/2)^2 * (cosh_sq_sub_sinh_sq v) -
        (sinh v^2 + 1/2) * (cosh_sq_sub_sinh_sq (η/2))
  simp only [argProd, eval_pow, eval_sub, eval_C, eval_X, s, ← mul_pow, aux]

theorem site_eval_rapidity (n : ℕ) (x : Index n → ℂ) (v η : ℂ)
    (hne : s (v+η/2) ≠ s (v-η/2)) :
    (site n (cosh η) x).eval (s v) =
      (Q n x).eval (s (v+η/2)) * (Q n x).eval (s (v-η/2)) + (1+s v) *
      (((T n x).eval (s (v+η/2)) * (Q n x).eval (s (v-η/2)) -
        (T n x).eval (s (v-η/2)) * (Q n x).eval (s (v+η/2))) /
        (s (v+η/2) - s (v-η/2))) :=
  site_eval (argSum_eval v η) (argProd_eval v η) hne n x

theorem site_plus (n : ℕ) (x : Index n → ℂ) (v η : ℂ)
    (hQ : (Q n x).eval (s v) = 0) (hne : s (v+η) ≠ s v) :
    (site n (cosh η) x).eval (s (v+η/2)) =
      -((1+s (v+η/2)) * (T n x).eval (s v) * (Q n x).eval (s (v+η))) /
        (s (v+η) - s v) := by
  have a : v+η/2+η/2 = v+η := by ring
  have b : v+η/2-η/2 = v := by ring
  rw [site_eval_rapidity _ _ _ _ (by rw [a,b]; exact hne), a, b, hQ]
  ring

theorem site_minus (n : ℕ) (x : Index n → ℂ) (v η : ℂ)
    (hQ : (Q n x).eval (s v) = 0) (hne : s v ≠ s (v-η)) :
    (site n (cosh η) x).eval (s (v-η/2)) =
      ((1+s (v-η/2)) * (T n x).eval (s v) * (Q n x).eval (s (v-η))) /
        (s v - s (v-η)) := by
  have a : v-η/2+η/2 = v := by ring
  have b : v-η/2-η/2 = v-η := by ring
  rw [site_eval_rapidity _ _ _ _ (by rw [a,b]; exact hne), a, b, hQ]
  ring

end XXZ.Step37.FcWronskian
