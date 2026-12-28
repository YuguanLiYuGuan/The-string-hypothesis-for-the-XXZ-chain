import XXZProofs.Chapter06
import Batteries.Tactic.Alias

/-!
# Lemma 6.1. Available positions and zeros of 1 + Ψ

Fix a finite list of rows and a compact interval K avoiding 0 and, on the circle, π. The
available positions of type j satisfy rL Re p_U(x) ∈ ℤ + 1/2. With probability tending to one
Ψ_U is holomorphic and nonzero near K, positions of one type are at least c₂/L apart, and each
lies exponentially close to a unique simple zero of 1 + Ψ_U, exhausting the zeros in a smaller
rectangle. Their counting measures on K, divided by rL, converge weakly in probability to
Tⱼ(x) dx.

Paper: thermal/13b_precision.tex:62-79 (lem:phase).
Equation labels: eq:separate.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter06.AvailablePositionsAndZeros

/-- For an ordinary easy-plane row j and a matching field z, evaluate (πrL)⁻¹ ∂ᵧ log|Ψ_U(x + iy)|
at y = 0. It converges uniformly in probability on the interval to −2σⱼ Tⱼ(x). -/
alias ordinary_row_derivative_limit := XXZ.Source.Gibbs.TBA.Bridge.Steps.eq61_ordinary

/-- Put N = rL. Under the phase bounds and the two margin conditions on E, distinct positions are
at least 1/(NM) apart. Each has a zero within E/b₀, and zeros above the interval map
injectively to positions in the enlarged interval. -/
alias positions_and_nearby_zeros := XXZ.Source.Gibbs.TBA.Bridge.Six.zeros_positions

/-- For a table ending at J with (u + v)α integral, one event of probability tending to one covers
all rows, including both terminal types. For every 0 < δ < L⁻² and every w at least δ from
every zero of 1 + Ψ in the larger rectangle, |1 + Ψ(w)| ≥ c₃δ max(1, |Ψ(w)|) in the smaller
rectangle. -/
alias separation_from_zeros_at_rational_angles := XXZ.Source.Gibbs.TBA.Bridge.Steps.separate_terminal

/-- Assume the normalized counts converge in probability on each allowed subinterval. For an
integrable, almost everywhere nonnegative density T on (a,b], the counting measures on [a,b]
divided by rL converge weakly in probability to T(x) dx there. -/
alias weak_convergence_on_an_interval := XXZ.Source.Gibbs.TBA.Bridge.Six.HasDensity.weak_positions

end XXZ.StringHypothesis.Chapter06.AvailablePositionsAndZeros
end
