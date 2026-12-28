import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Proposition 3.8. Separate limits for the two fused eigenvalues

Take M/L → ν in (0,1) and the matching field z, and write A = F(0,D) and B = F(1,D+1). For
fixed D ≥ 2 in an allowed row, the logarithmic derivatives divided by rL converge locally
uniformly in probability to G_D′/(2G_D) minus d_D for A and plus d_D for B. After
multiplication by p_D and cancellation of the poles, the absolute mean errors tend to zero
uniformly on compact sets and the operators are uniformly bounded there. At D = 1 the factors
are the edge weights themselves.

Paper: thermal/04_inversion.tex:450-488 (prop:separation).
Equation labels: eq:split, eq:limitAB, eq:normal.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.SeparateLimits

/-- For a fixed easy-plane row the probability tends to zero that A or B vanishes anywhere on a
permitted compact set or that either normalized derivative error reaches a prescribed positive
tolerance there. -/
alias logarithmic_derivatives_easy_plane := XXZ.Source.Gibbs.TBA.Bridge.Steps.split_plane

/-- For the easy-plane sector law, the supremum on K of the expected absolute error tends to zero
for each of A′B and AB′ divided by rLϖ₀ϖ_D. -/
alias absolute_mean_after_cancellation := XXZ.Source.Gibbs.TBA.Bridge.Steps.split_mean_plane

/-- For a fixed easy-plane row and compact K, the two cancelled expressions define bounded
operators on the full chain. The estimate uses all sectors and includes points where A or B
vanishes. -/
alias operator_bounds_after_cancellation := XXZ.Source.Gibbs.TBA.Bridge.Steps.CompactSplit.operator_plane

/-- Under the product and derivative estimates, conjugation symmetry and the holomorphic extension
hypotheses, log|A|/(rL) and log|B|/(rL) tend to the respective edge logarithms plus and minus
the same correction I_D. -/
alias limits_of_logarithmic_moduli := XXZ.Source.Gibbs.TBA.Inv.eq_315

/-- Under the same strip hypotheses, I_D is harmonic and odd in y. At y = 0 its normal derivative
is Im d_D plus the normal derivative of the logarithm of the modulus of the final edge factor. -/
alias normal_derivative_on_the_central_line := XXZ.Source.Gibbs.TBA.Inv.eq_316

end XXZ.StringHypothesis.Chapter03.SeparateLimits
end
