import XXZProofs.Chapter01
import Batteries.Tactic.Alias

/-!
# Theorem 1.2. The string hypothesis

For J ≠ 0, real b and 0 < ν ≤ 1/2, a unique z ≤ 0 satisfies ∂_z p(b,z) = ν−1/2. For the
prescribed bases and Baxter polynomials the root measures converge weakly in probability to
the measure of mass ν determined by the equilibrium densities, under the Gibbs law and under
conditioning on any sequence M_L/L → ν. For each deterministic h_L → ∞ with h_L/L → 0,
disjoint strings of deviation at most exp(−h_L) leave at most ε_L L physical roots uncovered
with probability tending to one, for some deterministic ε_L → 0. Only the equilibrium
densities attain equality in the Yang–Yang variational inequality, up to null sets.

The four string_hypothesis declarations give convergence of the deviations to zero.
For prescribed h_L and a deterministic discarded fraction ε_L in each regime, read these
together with the declarations for Theorem 6.3 and the corresponding deterministic bounds.

Paper: thermal/01_statement.tex:134-190 (thm:main).
Equation labels: eq:target, eq:therm.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter01.EquilibriumAndStrings

/-- At Δ = 1 the centres lie on the line and a string of length j has heights 2k−j−1. The sign
parameter also covers Δ = −1 by reversing b and the reduced energy. -/
alias string_hypothesis_isotropic := XXZ.Source.Gibbs.TBA.Bridge.JointPaper.all_isotropic

/-- For Δ > 1 the centres lie on the circle of period 2π and t = arcosh Δ. For either boundary
condition the equilibrium densities determine both the limiting root distribution and the
limit of the log sector partition function per site. -/
alias string_hypothesis_easy_axis := XXZ.Source.Gibbs.TBA.Bridge.JointPaper.all_easyAxis

/-- For 0 < α ≤ 1/2 the densities are indexed by the listed types. At rational α the joint basis
and its polynomials must satisfy the selection in Proposition 2.3, including at resonance. -/
alias string_hypothesis_easy_plane := XXZ.Source.Gibbs.TBA.Bridge.JointPaper.all_easyPlane

/-- For 1/2 < α < 1 impose the rational selection, when applicable, at α itself. The equilibrium
equations use 1−α and −b, and the limiting root measure uses the reversed and shifted heights. -/
alias string_hypothesis_obtuse_angle := XXZ.Source.Gibbs.TBA.Bridge.JointPaper.all_easyPlane_large_original

/-- For Δ = 1, prescribe the sequence h_L before choosing strings. The bounds on deviations
and discarded fractions hold for the same choice. -/
alias deterministic_deviation_isotropic := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_isotropic

/-- For Δ > 1 the deterministic deviation threshold also applies to strings whose centres are
read modulo the real period. -/
alias deterministic_deviation_easy_axis := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_easyAxis

/-- For irrational α below 1/2, the deviation bound controls the chosen strings
simultaneously, with convergence of the centre measures for each fixed type. -/
alias deterministic_deviation_irrational_angle := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_irrational

/-- For irrational α above 1/2, the equilibrium densities are evaluated at 1−α while the roots
are measured at α. -/
alias deterministic_deviation_obtuse_irrational_angle := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_irrational_large

/-- For rational α at or below 1/2 use the prescribed choice of basis, including the terminal
pair of string types. -/
alias deterministic_deviation_rational_angle_below_or_at_half := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_rational

/-- For 1/2 < α < 1 with 1−α = p/s in lowest terms, choose the strings for each law and sequence
h_L. The same choice gives the deviation bound and the limiting centre density per site, ρⱼ on
the line for periodic ends and 2ρⱼ on the positive half-line for open ends. -/
alias deterministic_deviation_at_rational_angle := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_rational_large_original

/-- Given convergence of finite roots and vanishing mass at infinity, the normalized sum over all
roots converges in probability for every continuous real test function on a compact target.
The map on finite roots respects the period, and the images of infinite roots are arbitrary. -/
alias root_measure_including_infinite_roots := XXZ.Source.Gibbs.TBA.Main.Regime.with_endpoints

end XXZ.StringHypothesis.Chapter01.EquilibriumAndStrings
end
