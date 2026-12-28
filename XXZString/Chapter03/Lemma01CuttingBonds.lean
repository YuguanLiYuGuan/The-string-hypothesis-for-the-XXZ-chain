import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Lemma 3.1. Cutting bonds and locality in imaginary time

Removing the boundary terms and cutting a bounded number of bonds gives a product of Gibbs
operators on free intervals. Both operator inequalities hold before and after normalization,
with constants independent of the lengths and the twist. For an observable on k intervals of
total length d, truncating the conjugation at distance ℓ gives a factorial tail for every
complex time τ.

Paper: thermal/03_gibbs.tex:36-65 (lem:cut).
Equation labels: eq:cut, eq:comm-tail.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.CuttingBonds

/-- With bounded real parameters, compare the full Gibbs operator and the tensor product on the
free intervals in both directions. The Boolean parameter u selects the normalized or
unnormalized operators. -/
alias gibbs_operator_comparison := XXZ.Source.Gibbs.Original.Growth.many_cuts

/-- Supplementary estimate. For H equal to the full Gibbs exponent and X the sum on the cut intervals, Θ = exp(−X/2)
exp(H/2) and its inverse both have norm at most √(c Cᵏ), where k counts cuts. -/
alias bounded_inverse_of_theta := XXZ.Source.Gibbs.Original.Growth.theta_many

/-- Supplementary estimate. For one cut in a free chain, restricting both exponents in Θ to the ℓ-neighbourhood of the
bond gives an operator norm error bounded by C/2^ℓ. -/
alias theta_near_one_cut := XXZ.Source.Gibbs.Original.Growth.theta_window

/-- For a union of k intervals, the error after truncating to distance ℓ is bounded by the
factorial series starting at ℓ+1. The same series starting at zero bounds the full conjugated
operator. -/
alias factorial_tail_for_local_conjugation := XXZ.Source.Gibbs.Original.Growth.cut_comm_tail

end XXZ.StringHypothesis.Chapter03.CuttingBonds
end
