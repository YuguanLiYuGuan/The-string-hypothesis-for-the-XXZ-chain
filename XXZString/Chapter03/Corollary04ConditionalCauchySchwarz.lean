import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Corollary 3.4. Conditional Cauchy–Schwarz inequality

For ε > 0, εL ≤ M ≤ (1−ε)L and sufficiently large L, consider the conditional expectation of
|⟨ψ, ABψ⟩|. Its upper bound is C L^(1/4) times the smaller of the two products ‖A*‖₂,₀ ‖B‖ and
‖A‖ ‖B‖₂,₀. Here ‖X‖₂,₀² is the expectation of X*X in the free Gibbs state at the matching
field.

Paper: thermal/03_gibbs.tex:405-415 (cor:CS).
Equation labels: eq:CS.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.ConditionalCauchySchwarz

/-- For any orthonormal energy eigenbasis of the sector, average the absolute matrix elements with
probabilities proportional to exp(−bEᵢ). The field z used in the free norms satisfies ∂_z
p(b,z) = M/L−1/2. -/
alias conditional_cauchy_schwarz := XXZ.Source.Gibbs.TBA.Bridge.Steps.cauchy_schwarz

end XXZ.StringHypothesis.Chapter03.ConditionalCauchySchwarz
end
