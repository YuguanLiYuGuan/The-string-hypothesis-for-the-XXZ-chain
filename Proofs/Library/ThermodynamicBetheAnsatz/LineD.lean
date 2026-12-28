import AnnalsGibbs.ClaudeTBAModes
import AnnalsGibbs.ClaudeTBAGapD

/-!
Definitions for the measures on the horizontal lines (13_matching.tex).  The transform in x of the potential V(θ,·) of a measure
on the cylinder is, up to a constant independent of θ, -(π/q) S(θ), S(θ) = ∫ EC(θ-θ') e^{iqx'} dμ.  The function S has a kink at θ
of the size of the restriction of μ to the line θ.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim

/-- cosh(q(π-|θ|))/sinh(πq), where |θ| ≤ π is the distance of θ from 0 on the circle. -/
def EC (q : ℝ) (θ : Circ) : ℝ := Real.cosh (q * (π - ‖θ‖)) / Real.sinh (π * q)

/-- S(θ) = ∫ EC(θ-θ') e^{iqx'} dm(θ',x'). -/
def SS (q : ℝ) (m : Measure (Circ × ℝ)) (θ : Circ) : ℂ :=
  ∫ p, (EC q (θ - p.1) : ℂ) * Complex.exp (q * p.2 * Complex.I) ∂m

/-- The transform of the restriction of m to the line at the phase θ. -/
def ML (q : ℝ) (m : Measure (Circ × ℝ)) (θ : Circ) : ℂ :=
  ∫ p in {p : Circ × ℝ | p.1 = θ}, Complex.exp (q * p.2 * Complex.I) ∂m

/-- ∂_θ log|sinh((x+iθ)/2)| = sin θ/(2(cosh x - cos θ)). -/
def kV (θ : Circ) (x : ℝ) : ℝ :=
  (AddCircle.toCircle θ : ℂ).im / (2 * (Real.cosh x - (AddCircle.toCircle θ : ℂ).re))

theorem toCircle_coe (θ : ℝ) : ((AddCircle.toCircle (θ : Circ) : Circle) : ℂ) = Complex.exp (θ * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 2
  have := Real.pi_pos
  push_cast
  field_simp

theorem kV_coe (θ x : ℝ) : kV (θ : Circ) x = Real.sin θ / (2 * (Real.cosh x - Real.cos θ)) := by
  unfold kV
  rw [toCircle_coe, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]

/-- At the phase π + s it is the derivative Th' of Th. -/
theorem kV_pi (s x : ℝ) : kV ((π + s : ℝ) : Circ) x = Th' x s := by
  rw [kV_coe, add_comm π s, Real.sin_add_pi, Real.cos_add_pi, sub_neg_eq_add]
  unfold Th'
  rw [neg_div]

/-- The derivative in the phase of the potential of μ; the two ends do not contribute. -/
def KV (μ : Measure Cyl) (θ : Circ) (x : ℝ) : ℝ := ∫ p, kV (θ - p.1) (x - p.2) ∂(mC μ)

#print axioms kV_pi
end XXZ.AnnalsGibbs.TBA.Ang
end
