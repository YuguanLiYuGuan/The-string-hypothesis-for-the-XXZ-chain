import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric input for the two resultant bounds in §4 of the arithmetic notes.
The parameter is Δ. The integral test polynomials are evaluated at X = 2Δ.
The support assumption for the XXZ weak limit is separate from this file. -/
noncomputable section
open Polynomial
namespace XXZ.Arithmetic

def S₀ : Set ℂ := {z | ‖z‖ ≤ 1 ∨ ‖z‖ ^ 4 ≤ ‖2 * z ^ 2 - 1‖}

def radius : ℝ := Real.sqrt (1 + Real.sqrt 2)

theorem one_le_radius : 1 ≤ radius := by
  unfold radius
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [Real.sqrt_nonneg (2 : ℝ)]

theorem norm_le_radius {z : ℂ} (h : z ∈ S₀) : ‖z‖ ≤ radius := by
  rcases h with h | h
  · exact h.trans one_le_radius
  have h' := h.trans (norm_sub_le (2 * z ^ 2) 1)
  rw [norm_mul, norm_pow, Complex.norm_ofNat, norm_one] at h'
  unfold radius
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  by_contra! hbig
  have hdiff : Real.sqrt 2 < ‖z‖ ^ 2 - 1 := by linarith
  have hs := pow_lt_pow_left₀ hdiff (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
  nlinarith

theorem one_le_two_radius : 1 ≤ 2 * radius := by linarith [one_le_radius]

theorem one_le_five_bound : 1 ≤ 16 * radius ^ 4 + 12 * radius ^ 2 + 1 := by
  linarith [pow_nonneg (by linarith [one_le_radius] : 0 ≤ radius) 4, sq_nonneg radius]

theorem norm_X_le {z : ℂ} (h : z ∈ S₀) :
    ‖((X : ℤ[X]).map (Int.castRingHom ℂ)).eval (2 * z)‖ ≤ 2 * radius := by
  rw [map_X, eval_X, norm_mul, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (norm_le_radius h) (by norm_num)

/-- U₄(X/2), the test polynomial at the four interior angles kπ/5. -/
def testFive : ℤ[X] := X ^ 4 - 3 * X ^ 2 + 1

theorem testFive_eval (z : ℂ) :
    (testFive.map (Int.castRingHom ℂ)).eval z = z ^ 4 - 3 * z ^ 2 + 1 := by
  simp [testFive]

theorem testFive_ne_zero : testFive ≠ 0 := by
  intro h
  have h' := testFive_eval 0
  norm_num [h] at h'

theorem norm_testFive_le {z : ℂ} (h : z ∈ S₀) :
    ‖(testFive.map (Int.castRingHom ℂ)).eval (2 * z)‖ ≤
      16 * radius ^ 4 + 12 * radius ^ 2 + 1 := by
  rw [testFive_eval,
    show (2 * z) ^ 4 - 3 * (2 * z) ^ 2 + 1 = 16 * z ^ 4 - 12 * z ^ 2 + 1 by ring]
  calc
    _ ≤ ‖16 * z ^ 4 - 12 * z ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖16 * z ^ 4‖ + ‖12 * z ^ 2‖ + ‖(1 : ℂ)‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat, norm_one]
      have hR := norm_le_radius h
      gcongr

private theorem im_of_sq_five {z : ℂ} (h : z ^ 2 = 5) : z.im = 0 := by
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  norm_num [sq] at hi hr
  have hm : z.re * z.im = 0 := by nlinarith
  rcases mul_eq_zero.mp hm with hr' | hi'
  · rw [hr'] at hr
    nlinarith [sq_nonneg z.im]
  · exact hi'

theorem testFive_root_real {z : ℂ} (hz : (testFive.map (Int.castRingHom ℂ)).eval z = 0) :
    z.im = 0 := by
  rw [testFive_eval,
    show z ^ 4 - 3 * z ^ 2 + 1 = (z ^ 2 - z - 1) * (z ^ 2 + z - 1) by ring] at hz
  rcases mul_eq_zero.mp hz with ha | hb
  · have h := im_of_sq_five (z := 2*z-1) (by linear_combination 4 * ha)
    norm_num at h
    linarith
  · have h := im_of_sq_five (z := 2*z+1) (by linear_combination 4 * hb)
    norm_num at h
    linarith

/-- At this point of the support bound both polynomial norm estimates are sharp. -/
def vertex : ℂ := radius * Complex.I

theorem norm_vertex : ‖vertex‖ = radius := by
  have hR : 0 ≤ radius := le_trans zero_le_one one_le_radius
  rw [vertex, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR,
    mul_one]

private theorem vertex_sq : vertex ^ 2 = -(radius : ℂ) ^ 2 := by
  rw [vertex, mul_pow, Complex.I_sq, mul_neg_one]

theorem vertex_mem : vertex ∈ S₀ := by
  right
  rw [norm_vertex, vertex_sq,
    show (2 : ℂ) * -(radius : ℂ) ^ 2 - 1 = Complex.ofReal (-(2 * radius ^ 2 + 1)) by
      push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hr : radius ^ 2 = 1 + Real.sqrt 2 := Real.sq_sqrt (by positivity)
  rw [show 4 = 2 * 2 by decide, pow_mul, hr]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem norm_X_vertex :
    ‖((X : ℤ[X]).map (Int.castRingHom ℂ)).eval (2 * vertex)‖ = 2 * radius := by
  rw [map_X, eval_X, norm_mul, Complex.norm_ofNat, norm_vertex]

theorem norm_testFive_vertex :
    ‖(testFive.map (Int.castRingHom ℂ)).eval (2 * vertex)‖ =
      16 * radius ^ 4 + 12 * radius ^ 2 + 1 := by
  have h : (2 * vertex) ^ 4 - 3 * (2 * vertex) ^ 2 + 1 =
      Complex.ofReal (16 * radius ^ 4 + 12 * radius ^ 2 + 1) := by
    push_cast
    rw [show (2 * vertex) ^ 4 = 16 * (vertex ^ 2) ^ 2 by ring, mul_pow, vertex_sq]
    ring
  rw [testFive_eval, h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

end XXZ.Arithmetic
