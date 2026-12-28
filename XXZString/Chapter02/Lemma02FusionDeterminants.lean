import XXZProofs.Chapter02
import Batteries.Tactic.Alias

/-!
# Lemma 2.2. Fusion determinants, recurrence and Plücker relation

Let the index i run over the integers and set uᵢ = w₀/2 + iη and Qᵢ = Q(2uᵢ−η). The initial
values F(i,i) = 0 and F(i,i+1) = ϖᵢ determine the fusion determinants by a three-term
recurrence. The identities hold as meromorphic functions of w₀, expressed in Lean by agreement
on punctured neighbourhoods.

Paper: thermal/02_spectrum.tex:284-329 (lem:determinant).
Equation labels: eq:edge, eq:finite.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter02.FusionDeterminants

/-- For each column of a homogeneous joint eigenbasis, the corresponding Q yields meromorphic
determinants, the edge identity, both initial values, the recurrence, the Plücker relation and
a criterion for removing poles. -/
alias fusion_determinants_of_eigenvector := XXZ.Source.Gibbs.TBA.IntegerGrid.determinants

/-- For every i ≤ j, the T–Q equation gives dⱼ F(i,j+2) = Λ(uⱼ) F(i,j+1) − aⱼ F(i,j) on a
punctured neighbourhood of each spectral point. -/
alias fusion_recurrence := XXZ.Source.Gibbs.TBA.IntegerGrid.Weight.recurrence

/-- F(i,i+n) has an analytic representative near the point if the initial edge and each
coefficient used in the recurrence have analytic representatives there and every divisor dⱼ is
nonzero there. -/
alias removable_poles_of_fusion_determinant := XXZ.Source.Gibbs.TBA.IntegerGrid.Weight.no_pole

/-- For an entire Q that is not identically zero and integers i < j, the product of neighbouring
determinants equals ϖᵢϖⱼ + F(i+1,j) F(i,j+1). The second term vanishes when j = i+1. -/
alias plucker_relation := XXZ.Source.Gibbs.TBA.IntegerGrid.plucker

end XXZ.StringHypothesis.Chapter02.FusionDeterminants
end
