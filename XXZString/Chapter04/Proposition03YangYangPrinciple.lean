import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Proposition 4.3. The Yang–Yang variational principle for Δ ≥ 1

For any admissible family put ρⱼ = Tⱼ − Hⱼ, and let c be the limiting hole mass. The sum of
the particle masses weighted by j is ν′ = (1 − c)/2. For real b and z ≤ 0 the candidate
pressure P bounds S′_YY − be′ + z(ν′ − 1/2) from above. Equality holds exactly when H and T
agree almost everywhere with the equilibrium densities in every positive row.

Paper: thermal/06_hyperbolic.tex:151-173 (prop:varaxis).
Equation labels: eq:massaxis, eq:energyaxis, eq:varaxis.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.YangYangPrinciple

/-- On the line, the second difference of mⱼ = ∫ Hⱼ is 2∫ ρⱼ for j ≥ 1, with m₀ = 1. The sequence
decreases to c ≥ 0 and the weighted series sums to (1 − c)/2. -/
alias isotropic_particle_mass := XXZ.Source.Gibbs.TBA.Main.eq_4_7_isotropic

/-- For densities on the circle, the linear constraint gives the same second difference of the
hole masses. The limit of j(mⱼ − mⱼ₊₁) is zero, which removes the boundary term in the
weighted sum. -/
alias easy_axis_particle_mass := XXZ.Source.Gibbs.TBA.Main.eq_4_7_easyAxis

/-- Given the isotropic solutions for all z and b, the entropy series converges for every
competitor. For z ≤ 0 the variational bound and equality criterion hold, with ∂_b P = −e and
∂_z P = ν − 1/2 at equilibrium. -/
alias isotropic_variational_principle := XXZ.Source.Gibbs.TBA.Main.prop_4_3_isotropic

/-- With t = arcosh Δ and Δ > 1, the equilibrium family on the circle attains P for every b and z
≤ 0. The equality criterion is rowwise almost everywhere, and both pressure derivatives
include z = 0. -/
alias easy_axis_variational_principle := XXZ.Source.Gibbs.TBA.Main.prop_4_3_easyAxis

end XXZ.StringHypothesis.Chapter04.YangYangPrinciple
end
