import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Lemma 3.5. Uniform bound and contraction on the quotient

Fix the auxiliary dimension D ≥ 2 and a compact set of allowed spectral parameters. In either
direction of passage the product Mₙ has uniformly bounded operator norm, and each auxiliary
entry of the quotient and its adjoint have free Gibbs norms bounded by C exp(−γn). The n spins
may lie in a longer free chain. The Lean estimates are entrywise, so summing over the fixed
auxiliary indices gives the full operator bound.

The preliminary comparison at infinite temperature is recorded here as a separate estimate.
It explains the use of the free Gibbs norm for the subsequent bounds.

Paper: thermal/04_inversion.tex:102-111 (lem:product).
Equation labels: eq:boundK.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.ContractionOnTheQuotient

/-- For ϕ = sinh and D = M+2, the row sign condition and |y| below the distances of kt to πℤ for 1
≤ k < D give uniform bounds on compact parameter sets with x ≠ 0. -/
alias hyperbolic_sine_product_bounds := XXZ.Source.Gibbs.Bond.hyperbolic_bounds

/-- For ϕ = sin the entrywise bounds hold for continuous parameter families on a compact space
with |y| < t and sin(x/2) ≠ 0. This includes the spectral region used for Δ > 1. -/
alias sine_product_bounds := XXZ.Source.Gibbs.Product.Sine.sine_bounds

/-- For the linear weight the admissible region is |y| < 1 and x ≠ 0. The estimates allow free
spins on either side of the interval and either order of passage. -/
alias linear_product_bounds := XXZ.Source.Gibbs.Product.Rational.rational_bounds

/-- At infinite temperature the average over N = M is bounded by the average over all basis vectors
times 2^L / choose(L,M), for 0 ≤ M ≤ L. -/
alias restriction_of_a_nonnegative_average := XXZ.Source.Sector.sector_average_le

/-- Apply positivity to squared norms of the errors in the joint eigenbasis. This is the comparison
preceding Lemma 3.5. -/
alias restriction_of_a_mean_square := XXZ.Source.Sector.sector_mean_square_le

/-- The indicator of N = M attains the factor for complex errors. A smaller universal factor would
fail on this indicator. -/
alias optimal_mean_square_factor := XXZ.Source.Sector.sector_mean_square_optimal

/-- For each ε > 0 one c > 0 works for all large L and every sector with |M/L − 1/2| ≥ ε. The factor
is at least exp(cL)/2. -/
alias exponential_cost_away_from_half_filling := XXZ.Source.Sector.sector_factor_exp_lower_bound

end XXZ.StringHypothesis.Chapter03.ContractionOnTheQuotient
end
