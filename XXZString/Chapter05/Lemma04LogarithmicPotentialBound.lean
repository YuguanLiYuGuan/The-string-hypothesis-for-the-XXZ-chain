import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Lemma 5.4. An integral bound for planar logarithmic potentials

Let μ be a finite positive measure invariant under complex conjugation, with total mass ν
including any mass at infinity. Sample fₓ(u) = V(x + iu) − ν log u at heights bₙ = n + yₙ,
where yₙ alternates between y and 1 − y. Take the positive part after summing the increments
with weights n from 1 through N. Its integral over [A,B] × [0,1] is at most C(B − A)ν,
uniformly in N and the starting parity.

Paper: thermal/10_axisroots.tex:102-111 (lem:logquad).
Equation labels: eq:logquad.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.LogarithmicPotentialBound

/-- On the one-point compactification the logarithmic kernel is zero at infinity. One C ≥ 0 works
for every conjugation-invariant finite positive measure, every A ≤ B and all sampling indices
n₀,N. -/
alias bound_on_the_compactified_plane := XXZ.Source.Gibbs.TBA.LogQuad.lemma_5_3

/-- For a measure μ on ℂ and an additional mass m ≥ 0 at infinity, the potential uses μ alone and
the subtraction uses ν = μ(ℂ) + m. The weighted positive part is integrable and satisfies the
same bound. -/
alias bound_with_separate_mass_at_infinity := XXZ.Source.Gibbs.TBA.Main.lemma_5_3

end XXZ.StringHypothesis.Chapter05.LogarithmicPotentialBound
end
