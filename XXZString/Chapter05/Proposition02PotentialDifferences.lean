import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Proposition 5.2. Differences of logarithmic potentials in the easy plane

For 0 < α ≤ 1/2 choose the field by ∂_z p = ν − 1/2 along sectors with M/L → ν ∈ (0,1/2]. Each
subsequence of lengths has a further subsequence on which, for almost every sample sequence,
every weak limit μ of the normalized root measures has the following property. For each fixed
strict segment (i,j) the potential satisfies V(2uⱼ − η) − V(2uᵢ + η) = 𝓘_D(x,y) almost
everywhere in its strip, where D = j − i.

Paper: thermal/09_segments.tex:185-189 (prop:segments).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.PotentialDifferences

/-- For irrational α, 0 < ν ≤ 1/2 and fixed D,N, the sum of the probabilities of an exceptional
segment over N successive translates has limsup at most one for almost every starting point.
The threshold for |Z − 1| + |W − 1| is exp(−√L). -/
alias count_exceptional_translates := XXZ.Source.Gibbs.TBA.Original.full_count_mean

/-- Given the row data 𝓘 and any tolerance ε > 0, the expected area where the potential difference
for the finite chain differs from 𝓘 by at least ε tends to zero on compact subsets of the row
strip. -/
alias convergence_of_potential_differences_in_measure := XXZ.Source.Gibbs.TBA.Bridge.Steps.diff_plane

/-- For rational and irrational α the extracted limits are reflection invariant and have total
mass ν. On row j the two heights differ from the height φ_D + y by ±(u + v − 1)t and the value
at the positive shift minus that at the negative shift equals 𝓘 almost everywhere. -/
alias potential_difference_for_weak_limits := XXZ.Source.Gibbs.TBA.Bridge.Steps.weak_plane

end XXZ.StringHypothesis.Chapter05.PotentialDifferences
end
