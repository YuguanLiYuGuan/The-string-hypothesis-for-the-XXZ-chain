import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Proposition 5.5. Root measures for the isotropic and easy-axis chains

Fix M/L → ν ∈ (0,1/2] and ∂_z p = ν − 1/2. For Δ ≥ 1 the limiting line measures at heights (j
− 1)t and (j + 1)t differ by ρⱼ dx, with ρⱼ = Tⱼ − Hⱼ. Their total mass determines the unique
limit, with no mass left at infinity. The empirical root measures normalized by rL converge
weakly in probability along the full sequence.

Paper: thermal/10_axisroots.tex:149-160 (prop:axisroots).
Equation labels: eq:axisjump.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.AxisRootMeasures

/-- At Δ = 1 the density on the line of integer height k is the sum of ρⱼ for j = |k| + 1 + 2i and
i ≥ 0. Each weak limit after extraction has zero mass off these lines and at infinity. -/
alias isotropic_measure_on_each_line := XXZ.Source.Gibbs.TBA.Original.Chain.law_isotropic

/-- For Δ > 1 the limiting measure at height kt has density given by the sum of ρⱼ for j = |k| + 1
+ 2i, i ≥ 0. Neither end of the compactified cylinder carries mass. -/
alias easy_axis_measure_on_each_line := XXZ.Source.Gibbs.TBA.Original.Chain.law_easyAxis

/-- For each continuous real test function on the one-point compactification of ℂ and each ε > 0,
the probability of an integral error at least ε tends to zero under the sector Gibbs law. -/
alias isotropic_weak_convergence_in_probability := XXZ.Source.Gibbs.TBA.Original.prob_isotropic

/-- For each continuous real test function in the compactifying coordinate of the cylinder, the
normalized root integral converges in probability to the integral against the equilibrium
string measure. -/
alias easy_axis_weak_convergence_in_probability := XXZ.Source.Gibbs.TBA.Original.prob_easyAxis

end XXZ.StringHypothesis.Chapter05.AxisRootMeasures
end
