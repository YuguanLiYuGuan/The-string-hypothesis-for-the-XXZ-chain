import XXZ.PhaseThreeLinkOrder
import XXZ.PhaseThreeFixedChebyshev

/-! Step 61, fixed angle, §6. The anisotropy is x/2, so the energy
of the chain with hopping coefficient 1/x is E/x. -/

noncomputable section
open Matrix Finset Filter Real
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

variable {n : ℕ}

def orderAt (x : ℝ) (a : order n) : Mat n :=
  (a.val.map realMap).map (Polynomial.eval x)

/-- An integer input with the projection bound at every real |x| ≥ 1. -/
def UniformInput (v : Word n → ℝ) : Prop :=
  (∀ s, v s ∈ ({-1, 0, 1} : Set ℝ)) ∧
  ∀ (x : ℝ), 1 ≤ |x| → ∀ (E : ℝ) (φ : Word n → ℝ),
    0.499 * n ≤ |E/x| → ∑ s, φ s ^ 2 ≤ 1 →
      (hopping n + (x / 2) • W n) *ᵥ φ = E • φ →
        |φ ⬝ᵥ v| ≤ exp (-γ * n ^ 2 + 4 * n)

end XXZ.Step61.Fixed
