import ProofBetheFrameDefs

/-! Projected open-chain parameters are boundary ratios. The real
boundary field in the scaled weights is recovered before taking limits. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Complex
open AnnalsGibbs.Q.Generic.ABA
open scoped ComplexConjugate

variable {z p : ℂ} {t : ℝ}

def field (z : ℂ) (t : ℝ) (p : ℂ) : ℝ := (-(p * Limit.s z (I*t))/2).re

theorem ratio_field (hz : conj z = z ∨ conj z = -z)
    (he : Limit.s z (I*t) ≠ 0) (hp : conj p = -p) :
    Limit.ratio z t (field z t p) = p := by
  have h := (Limit.weights hz t).symm
  have hs : conj (Limit.s z (I*t)) = -Limit.s z (I*t) := by
    change conj ((Limit.weights hz t).s ((Limit.weights hz t).η)) = _
    rw [← h.real_s,h.imaginary,h.odd_s]
    rfl
  have hh : conj (-(p * Limit.s z (I*t))/2) = -(p * Limit.s z (I*t))/2 := by
    rw [map_div₀,map_neg,map_mul,hp,hs,neg_mul_neg]
    rw [AnnalsGibbs.Q.conjugate_two]
  have hreal : (field z t p : ℂ) = -(p * Limit.s z (I*t))/2 :=
    Complex.conj_eq_iff_re.mp hh
  rw [Limit.ratio,hreal,div_eq_iff he]
  ring

theorem field_ratio (he : Limit.s z (I*t) ≠ 0) (b : ℝ) :
    field z t (Limit.ratio z t b) = b := by
  rw [field,Limit.ratio,div_mul_cancel₀ _ he,neg_neg,mul_div_cancel_left₀ _ two_ne_zero,ofReal_re]

theorem nonzero (hz : z ≠ 0) (he : sinh (z*(I*t)) ≠ 0) : Limit.s z (I*t) ≠ 0 := by
  rw [Limit.s_ne hz]
  exact mul_ne_zero (inv_ne_zero hz) he

#print axioms ratio_field
#print axioms field_ratio
end XXZ.Annals55.BetheFrame
