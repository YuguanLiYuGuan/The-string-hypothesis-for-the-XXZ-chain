import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normalization of (primitive) in §5.6. Push the real line into
the compact interval [-1,1] by t=tanh y before differentiating. -/
noncomputable section
namespace XXZ.StringsIX.Odd
open Complex Set
set_option maxHeartbeats 1000000

def strip := {z : ℂ | |z.im| < Real.pi/2}
def R (z : ℂ) (t : ℝ) := cosh z - sinh z * t
def R' (z : ℂ) (t : ℝ) := sinh z - cosh z * t
def slope (z : ℂ) (t : ℝ) := R' z t / R z t

theorem strip_open : IsOpen strip := isOpen_lt (continuous_im.abs) continuous_const

theorem r_pos {z : ℂ} (hz : z ∈ strip) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    0 < (R z t).re := by
  have hc : 0 < Real.cos z.im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hz)
  have hu : 0 < (exp z).re := by rw [exp_re]; positivity
  have hv : 0 < (exp (-z)).re := by rw [exp_re,neg_im,Real.cos_neg]; positivity
  have e : (R z t).re = ((exp z).re * (1-t)+(exp (-z)).re*(1+t))/2 := by
    have e₁ : R z t = (exp z * (1-(t:ℂ))+exp (-z)*(1+t))/2 := by
      rw [R,cosh,sinh]
      ring
    rw [e₁]
    simp [mul_re]
  rw [e]
  rcases lt_or_eq_of_le ht.2 with h|rfl
  · exact half_pos <| add_pos_of_pos_of_nonneg (mul_pos hu (by linarith))
      (mul_nonneg hv.le (by linarith [ht.1]))
  · simpa using hv

theorem regular {z : ℂ} (hz : z ∈ strip) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    R z t ∈ slitPlane := Or.inl (r_pos hz ht)

theorem ratio (z : ℂ) (y : ℝ) : R z (Real.tanh y) = cosh (z-y)/cosh y := by
  have hy : cosh (y:ℂ) ≠ 0 := by
    rw [← ofReal_cosh,ofReal_ne_zero]; exact (Real.cosh_pos _).ne'
  rw [R,ofReal_tanh,tanh_eq_sinh_div_cosh,cosh_sub]
  field_simp

theorem slope_eq (z : ℂ) (y : ℝ) : slope z (Real.tanh y) = tanh (z-y) := by
  have hy : cosh (y:ℂ) ≠ 0 := by
    rw [← ofReal_cosh,ofReal_ne_zero]; exact (Real.cosh_pos _).ne'
  have h : R' z (Real.tanh y) = sinh (z-y)/cosh y := by
    rw [R',ofReal_tanh,tanh_eq_sinh_div_cosh,sinh_sub]
    field_simp
  rw [slope,h,ratio,div_div_div_cancel_right₀ hy,tanh_eq_sinh_div_cosh]

theorem local_deriv {z : ℂ} (hz : z ∈ strip) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (fun a => log (R a t)) (slope z t) z :=
  ((hasDerivAt_cosh z).sub ((hasDerivAt_sinh z).mul_const (t:ℂ))).clog (regular hz ht)

#print axioms regular
#print axioms ratio
#print axioms slope_eq
#print axioms local_deriv
end XXZ.StringsIX.Odd
end
