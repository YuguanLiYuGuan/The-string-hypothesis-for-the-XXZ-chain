import AnnalsGibbs.LimitVIISelection
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The three physical choices of weights as functions of Δ. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
set_option maxHeartbeats 1400000

open scoped ComplexConjugate

def scale (Δ : ℝ) : ℂ := if Δ < 1 then 1 else if 1 < Δ then I else 0
def angle (Δ : ℝ) : ℝ :=
  if Δ < 1 then Real.arccos Δ else if 1 < Δ then Real.arcosh Δ else 1

theorem physical {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (conj (scale Δ) = scale Δ ∨ conj (scale Δ) = -scale Δ) ∧
    (scale Δ = 0 → angle Δ = 1) ∧ Limit.s (scale Δ) (I * angle Δ) ≠ 0 ∧
    Limit.c (scale Δ) (I * angle Δ) = Δ := by
  rcases lt_trichotomy Δ 1 with h|h|h
  · have hs := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr h)
      (Real.arccos_lt_pi.mpr (by linarith : -1 < Δ))
    simp only [scale,angle,ite_eq_left h]
    refine ⟨Or.inl (map_one _),fun e => (one_ne_zero e).elim,?_,?_⟩
    · rw [Limit.s_ne one_ne_zero,one_mul,inv_one,one_mul,mul_comm I,sinh_mul_I,
        ← ofReal_sin]
      exact mul_ne_zero (ofReal_ne_zero.mpr hs.ne') I_ne_zero
    · rw [Limit.c,one_mul,mul_comm I,cosh_mul_I,← ofReal_cos,Real.cos_arccos (by linarith) h.le]
  · subst Δ
    simp [scale,angle,Limit.c,Limit.s_zero]
  · simp only [scale,angle,ite_eq_right h.not_gt,ite_eq_left h]
    refine ⟨Or.inr conj_I,fun e => (I_ne_zero e).elim,
      (Limit.trig_denominator _).mpr (Real.arcosh_pos h).ne',?_⟩
    rw [Limit.c,← mul_assoc,I_mul_I,neg_one_mul,cosh_neg,
      ← ofReal_cosh,Real.cosh_arcosh h.le]

#print axioms physical

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
