import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Proposition 3.2. Pressure, bulk state and local central limit theorem

The pressure p(b,z) is independent of the boundary conditions, even and strictly convex in z.
For M/L → ν in (0,1), the matching fields satisfy ∂_z p(b,z_L) = M/L−1/2 for all large L and
converge to the unique field for ν. At z_L the sector has probability of order 1/√L, with an
explicit leading constant for free ends. Local free expectations approach a
translation-invariant bulk state exponentially in the distance to the ends.

Paper: thermal/03_gibbs.tex:102-154 (prop:pressure).
Equation labels: eq:free-pressure, eq:localclt, eq:cluster.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.PressureAndBulkState

/-- Near any real (Δ,b,z), with Δ real and b,z allowed to be complex, the free partition function
divided by exp(Lp) differs from a holomorphic amplitude by O(exp(−γL)). The amplitude is
positive at real parameters. -/
alias free_partition_function_expansion := XXZ.Source.Gibbs.Original.Propagation.uniform_expansion

/-- For 0 < ν < 1 the fields z_L converge to z, with z ≤ 0 when ν ≤ 1/2. Multiplying the free
probability of N = M by √(2πL ∂_z²p(b,z_L)) gives a limit of one. -/
alias matching_fields_and_local_limit := XXZ.Source.Gibbs.TBA.Bridge.AFC.matched_fields

/-- For M/L in a compact subinterval of (0,1), the log partition function in that sector is
L[p(b,z_L)−z_L(M/L−1/2)] − (log L)/2 + O(1), uniformly for both boundaries and bounded
parameters. -/
alias sector_partition_function := XXZ.Source.Gibbs.TBA.Bridge.AFC.sector_log

/-- On each compact set of real (Δ,b,z), one complex radius for (b,z) works for every support
length and placement. Free partition functions have no zeros there, and the bulk estimate for
a local operator requires at least one site on each side. -/
alias bulk_expectation_on_compact_parameter_sets := XXZ.Source.Gibbs.Original.Insertion.Review.compact_bulk

end XXZ.StringHypothesis.Chapter03.PressureAndBulkState
end
