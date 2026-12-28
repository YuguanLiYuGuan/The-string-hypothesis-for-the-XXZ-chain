import XXZProofs.Chapter06
import Batteries.Tactic.Alias

/-!
# Lemma 6.4. The partition function with an impurity

For each impurity dimension d ≥ 1 and real b,z, the ratio of partition functions converges
locally uniformly in y where g_d(y) ≠ 0. Its limit Z_d is holomorphic in y and real analytic
in b, and for each d it is nonzero at some allowed y. For k thermal pairs, the normalized
column expression agrees with Z_d at the sum of the k parameters in every coefficient that
uses each parameter at most once.

Paper: thermal/13c_distinct.tex:68-79 (lem:imp).
Equation labels: eq:impseries.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter06.ImpurityPartitionFunction

/-- For rational, trigonometric or hyperbolic weights with φ(η) ≠ 0, take d = m + 1. For each
subset S of the k thermal pairs, the coefficient divided by g_d(y)ᵏ equals the derivative of
order |S| of Z_d at b = 0, including the constant term for S empty. -/
alias impurity_ratio_limit := XXZ.Source.Gibbs.TBA.Bridge.ImpZ.insertion

/-- At each y with g_d(y) ≠ 0, extend the dependence of Z_d on b to a complex analytic function
near 0. For every k the same extension gives the coefficient identity modulo the squares of
the k thermal parameters. -/
alias impurity_ratio_analytic_extension := XXZ.Source.Gibbs.TBA.Bridge.ImpZ.extension

end XXZ.StringHypothesis.Chapter06.ImpurityPartitionFunction
end
