import XXZProofs.AppendixA
import Batteries.Tactic.Alias

/-!
# Lemma A.1. Counting zeros on a common contour

Fix u,v ≥ 1 and suppose that Qᵢ and the nonvanishing weights are holomorphic near the compact
set. Require Qᵢ to have no boundary zeros and each sum Fᵢⱼ over a proper subinterval to be
holomorphic. If both ends dominate every interior edge on the four intervals, the zero counts
qᵢ determine a nonnegative difference m_U. With the additional boundary estimates for Ψ, the
sum F over the edges 0 through u has N_U − m_U zeros, counted with multiplicity.

Paper: appendices/fus_roots.tex:10-35 (lem:local-count).
-/

noncomputable section
namespace XXZ.StringHypothesis.AppendixA.LocalZeroCounts

/-- Shift the edge indices by v, so that (L,b,e,R) = (0,v,u+v,u+2v). The comparisons on [b,e],
[L,b], [e,R] and [L,R] give the dominance inequalities used in the count. -/
alias dominance_from_four_intervals := XXZ.Source.Strings.FourArcs.four_dominates

/-- For ε ≥ 0 with (R + 1)ε < 1, in the original indices q₁ = qᵤ is the minimum among q₁,…,qᵤ and
q₀ = qᵤ₊₁ ≤ qᵤ. Consequently qᵤ − qᵤ₊₁ = q₁ − q₀. -/
alias minimum_and_difference_of_zero_counts := XXZ.Source.Strings.FourArcs.counts

/-- Let ε → 0 and assume Ψ approximates Y₀/Yᵤ on the boundary with relative error O(ε). If 1 + Ψ
has no boundary zeros and ε max(1, |Ψ|) = o(|1 + Ψ|) uniformly there, then for all
sufficiently large indices Rouché’s theorem gives N_U − m_U zeros of the sum over edges 0
through u. In particular m_U ≤ N_U. -/
alias zero_count_from_phase_comparison := XXZ.Source.Strings.FourArcs.zeros

end XXZ.StringHypothesis.AppendixA.LocalZeroCounts
end
