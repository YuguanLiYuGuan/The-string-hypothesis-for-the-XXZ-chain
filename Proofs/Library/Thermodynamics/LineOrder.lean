import XXZ.PhaseFourLineCut

/-! Step 70 §6. The constant part common to all edges is omitted.
Indices here run over ℤ, before restricting to a segment. -/
noncomputable section
open MeasureTheory Real Set
namespace XXZ.Step70.Angular
open Angles Harmonic Fusion
attribute [local instance] Harmonic.period

def level (μ : Measure Cylinder) (x a : ℝ) (θ : CircleAngle) (i : ℤ) :=
  field x a θ i - U μ x (θ+i • turn a-half a) - U μ x (θ+i • turn a+half a)

def StrictComparison (μ : Measure Cylinder) (a : ℝ) : Prop :=
  ∀ (θ : CircleAngle) (i j : ℤ), i ≠ j →
    (∀ k ∈ uIcc i j, k ≠ j → score a θ j < score a θ k) →
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, x ≠ 0 → c / cosh x ≤ level μ x a θ j - level μ x a θ i

end XXZ.Step70.Angular
end
