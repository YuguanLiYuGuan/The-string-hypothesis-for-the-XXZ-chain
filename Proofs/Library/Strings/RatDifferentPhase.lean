import StringsIX.RatDifferentSite
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Nonzero endpoint factors for the three infinite tables.
In the easy plane integer multiples of π may be added to the phase. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {W : Q.Weights} {t : ℝ}

def Separated (W : Q.Weights) (q : ℝ) :=
  ∀ n : ℤ, n ≠ 0 → phi W (n*W.η + I*q) ≠ 0

theorem Separated.nonzero (h : Separated W 0) : W.s W.η ≠ 0 := by
  have he := h 2 (by decide)
  rw [phi,show ((2:ℤ)*W.η + I*((0:ℝ):ℂ))/2 = W.η by push_cast;ring] at he
  exact he

theorem separated_linear : Separated Q.rational 0 := by
  intro n hn
  change ((n:ℂ)*I + I*((0:ℝ):ℂ))/2 ≠ 0
  rw [ofReal_zero,mul_zero,add_zero]
  exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) I_ne_zero) (by norm_num)

theorem separated_sin (ht : t ≠ 0) : Separated (Q.trigonometric t) 0 := by
  intro n hn
  change sin (((n:ℂ)*(I*t) + I*((0:ℝ):ℂ))/2) ≠ 0
  rintro hz
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hz
  have he := congrArg Complex.im hk
  simp [hn,ht] at he

theorem separated_sinh (ht : Irrational (t / Real.pi)) (m : ℤ) :
    Separated (Q.hyperbolic t) (m*Real.pi) := by
  intro n hn
  change sinh (((n:ℂ)*(I*t) + I*((m*Real.pi:ℝ):ℂ))/2) ≠ 0
  rw [show (((n:ℂ)*(I*t) + I*((m*Real.pi:ℝ):ℂ))/2) =
    (((n*t+m*Real.pi)/2:ℝ):ℂ)*I by push_cast;ring,sinh_mul_I,←ofReal_sin]
  refine mul_ne_zero (ofReal_ne_zero.mpr ?_) I_ne_zero
  intro hz
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hz
  apply ht.ne_rational (2*k-m) n
  rw [div_eq_div_iff Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)]
  push_cast
  linear_combination -2 * hk

theorem separated_sinh_zero (ht : Irrational (t / Real.pi)) :
    Separated (Q.hyperbolic t) 0 := by
  simpa using separated_sinh ht 0

#print axioms XXZ.AnnalsGibbs.Distinct.Separated.nonzero
#print axioms XXZ.AnnalsGibbs.Distinct.separated_linear
#print axioms XXZ.AnnalsGibbs.Distinct.separated_sin
#print axioms XXZ.AnnalsGibbs.Distinct.separated_sinh
end XXZ.AnnalsGibbs.Distinct
end
