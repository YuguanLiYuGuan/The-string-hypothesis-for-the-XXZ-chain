import XXZProofs.Chapter06
import Batteries.Tactic.Alias

/-!
# Lemma 6.5. Linear independence of two total densities

Take distinct types j,k ≥ 1 and a nonempty interval (u,v). If pTⱼ(x) + qTₖ(x) = 0 throughout
(u,v), then p = q = 0. This holds for Δ ≥ 1 and for irrational easy-plane angles, with 1 − α
and −b used when α > 1/2. At a rational angle the two terminal types have the same total
density.

The proof compares both minors before division. For v = 1 the second coefficient of the
minor of length one vanishes. The undivided identities also apply at zeros of a minor.

Paper: thermal/13c_distinct.tex:177-181 (lem:different).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter06.DistinctTotalDensities

/-- At Δ = 1 assume the nonlinear and linear equations in the stated solution classes. Any real
linear relation between two distinct total densities on an open interval has both coefficients
zero. -/
alias isotropic_total_densities_independent := XXZ.Source.Gibbs.TBA.Main.lemma_6_4_isotropic

/-- For Δ > 1 and t = arcosh Δ, evaluate the equilibrium densities on the circle at the image of
each real x in (u,v). A relation on this interval already forces p = q = 0. -/
alias easy_axis_total_densities_independent := XXZ.Source.Gibbs.TBA.Main.lemma_6_4_easyAxis

/-- For irrational 0 < α ≤ 1/2 and arbitrary real b,z, the two equilibrium total densities for j ≠
k are linearly independent on every open interval with u < v. -/
alias irrational_angle_total_densities_independent := XXZ.Source.Gibbs.TBA.Bridge.ImpZ.lemma_6_4

/-- For these irrational angles, fix any real c and distinct positive indices j,k. The equality
Tⱼ(x) = cTₖ(x) holds at only finitely many points of any compact interval [u,v]. -/
alias finitely_many_points_with_given_ratio := XXZ.Source.Gibbs.TBA.Bridge.ImpZ.ratio_finite

/-- Write the two Plücker identities with W = F_{−1,1} and N = exp(b f₋). Where F = F_{0,d} is
nonzero the quotient has the two differentiated coefficients of the paper. -/
alias quotient_from_the_two_plucker_identities := XXZ.Source.Minors.logarithmic_derivative_of_minor

/-- For every d ≥ 1 the displayed quotient identity holds wherever F_{0,d} is nonzero in a punctured
neighbourhood of zero. Elsewhere the undivided identities suffice. -/
alias logarithmic_derivative_near_the_pole := XXZ.Source.Minors.impurity_logarithmic_derivative

end XXZ.StringHypothesis.Chapter06.DistinctTotalDensities
end
