import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Lemma 5.1. Exponential estimates on strict segments

Both ends of a strict segment have larger edge weights than every interior edge. For 0 < α ≤
1/2 and M/L → ν ∈ (0,1/2], fix such a segment of length D ≥ 2 and split it at its interior
maximum. For almost every observation point the sum |ξ| + |a_L| + |a_R| is exponentially small
in L with probability tending to one under the sector Gibbs law. The rate may depend on the
point and the segment.

Paper: thermal/09_segments.tex:117-121 (lem:xi).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.StrictSegments

/-- For almost every point and each strict segment (i,j) with unique interior maximum k, some γ >
0 gives the bound 42 exp(−γrL) with probability tending to one. The same event requires all
four denominators to be nonzero. -/
alias exponential_bound_at_a_split := XXZ.Source.Gibbs.TBA.Original.Sel.xi_path

/-- Given the factorization of each Baxter function into its roots, the estimate applies at almost
every (x,y) with |y| < πcⱼ on a fixed row j. The denominator of ξ is nonzero on the event in
the conclusion. -/
alias exponential_bound_in_a_row := XXZ.Source.Gibbs.TBA.Original.Sel.xi_points

/-- Fix a compact set inside the row strip and an area tolerance δ > 0. Some γ > 0 makes the
probability tend to zero that the denominator vanishes or the sum reaches exp(−γrL) on a set
of area at least δ. -/
alias exceptional_area_on_compact_sets := XXZ.Source.Gibbs.TBA.Original.Sel.xi_plane_path

end XXZ.StringHypothesis.Chapter05.StrictSegments
end
