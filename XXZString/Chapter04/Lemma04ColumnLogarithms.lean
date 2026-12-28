import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Lemma 4.4. Logarithms of the reduced column eigenvalues

Fix the allowed pairs with real centres and vary their displacements λ near zero. One
neighbourhood works for all auxiliary dimensions D ≥ 1 and all x with |Im x| ≤ t. The reduced
eigenvalue stays nonzero, so its logarithmic increment Γ_D is analytic and uniformly bounded.
For D = j + 1, eliminating Γ_D leaves the scalar contributions to the equations for l and h.

Paper: thermal/07_thermal.tex:9-65 (lem:collog).
Equation labels: eq:residual, eq:axissource, eq:massiver.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.ColumnLogarithms

/-- At Δ = 1 the reduced eigenvalue is nonzero on |Im x| ≤ 1. The function Γ_D is jointly analytic
in λ and x there and satisfies |Γ_D| ≤ 3/4 for every D ≥ 1. -/
alias isotropic_column_logarithm := XXZ.Source.Gibbs.TBA.Bridge.Steps.log_strip_line

/-- For Δ > 1 the strip has half-width arcosh Δ. A common neighbourhood of λ = 0 gives joint
analyticity and the bound 3/4 for every logarithmic increment Γ_D. -/
alias easy_axis_column_logarithm := XXZ.Source.Gibbs.TBA.Bridge.Steps.log_strip_circle

/-- For all sufficiently small displacements, the two fused ratios have limits at the removable
singularities on the real line. Their logarithms give the convolution equations and the
increment of the dominant column eigenvalue. -/
alias isotropic_column_elimination := XXZ.Source.Gibbs.TBA.Bridge.Steps.elim_isotropic

/-- For Δ > 1 the logarithmic increments and the scalar terms are 2π-periodic. The convolution
equations descend to the circle, and the dominant column eigenvalue at λ = 0 is 2 cosh(z/2). -/
alias easy_axis_column_elimination := XXZ.Source.Gibbs.TBA.Bridge.Steps.elim_easyAxis

end XXZ.StringHypothesis.Chapter04.ColumnLogarithms
end
