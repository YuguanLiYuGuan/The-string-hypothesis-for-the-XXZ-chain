import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Corollary 5.8. The logarithmic derivative of Q at a fixed point

Let α = p/s in lowest terms with 0 < α ≤ 1/2. Fix w = x + i(π + y) with x ≠ 0 and |y| < π/s.
For both resonant and nonresonant boundaries the normalized logarithmic derivative Q′(w −
η₀)/(rL Q(w − η₀)) converges in probability to 𝓟(w) in the matching sector. The hypothesis
requires Q(w − η₀) ≠ 0 for every length and sample. Discreteness of
the union of the zero sets over all lengths is not asserted.

Paper: thermal/11_resonance.tex:265-276 (cor:Qlimit).
Equation labels: eq:Pconv.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.BaxterLogarithmicDerivative

/-- Use the prescribed bases, the terminal row data and M/L → ν = 1/2 + ∂_z p ∈ (0,1/2]. The
hypothesis hw excludes zeros sample by sample before the probability limit is taken. -/
alias logarithmic_derivative_at_a_fixed_point := XXZ.Source.Gibbs.TBA.Bridge.Steps.terminal_point

end XXZ.StringHypothesis.Chapter05.BaxterLogarithmicDerivative
end
