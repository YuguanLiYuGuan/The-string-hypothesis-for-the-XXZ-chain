import XXZProofs.Chapter06
import Batteries.Tactic.Alias

/-!
# Lemma 6.2. Strict dominance of the end edges

For an ordinary row with lengths u and v, compare the edge potentials on [0,u], [−v,0],
[u,u+v] and [−v,u+v]. For a terminal pair the intervals are [0,u] and [u,s]. Each end value
strictly exceeds every interior value, even when the ends have equal values. The continuous
representatives give a common positive margin on a thin rectangle for any fixed finite list of
rows.

Paper: thermal/13b_precision.tex:144-155 (lem:dominance).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter06.DominanceOfEndEdges

/-- At Δ = 1 fix a compact K away from 0 and a maximum row N. From each subsequence of lengths one
can extract a further subsequence along which almost surely all weak limits have a common
positive margin between heights ±j and ±i for i < j ≤ N of the same parity, even after small
vertical shifts. -/
alias isotropic_edge_margin := XXZ.Source.Gibbs.TBA.Original.Chain.margin_chain_isotropic

/-- For Δ > 1 put t = arcosh Δ and project K to the circle away from 0. After the indicated
subsequence selection, almost surely every limiting measure gives a common positive margin
between the shifted heights ±jt and ±it for i < j ≤ N of the same parity. -/
alias easy_axis_edge_margin := XXZ.Source.Gibbs.TBA.Original.Chain.margin_chain_easyAxis

/-- Given strict dominance for the continuous differences on each arc, choose one ε > 0 for all
the arcs over [x₁,x₂] away from 0. The original potentials satisfy the gap bound ε almost
everywhere in the resulting rectangle. -/
alias common_margin_for_finitely_many_arcs := XXZ.Source.Gibbs.TBA.Original.AF.finite_gap

/-- At an irrational angle and z ≤ 0, any finite truncation of the infinite table admits one
rectangle and a positive margin for all its edge comparisons. This includes z = 0. -/
alias irrational_angle_edge_margin := XXZ.Source.Gibbs.TBA.Original.AF.rowsN_gap

/-- When the table ends at J and z ≤ 0, the same positive margin holds for all ordinary rows and
for the two choices of starting edge in the terminal pair. -/
alias rational_angle_edge_margin := XXZ.Source.Gibbs.TBA.Original.AF.rowsJ_gap

end XXZ.StringHypothesis.Chapter06.DominanceOfEndEdges
end
