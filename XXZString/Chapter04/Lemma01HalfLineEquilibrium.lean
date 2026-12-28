import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Lemma 4.1. Equilibrium equations on the half-line of string lengths

At fixed real field z, first solve for the logarithm l of the hole-to-particle ratio, then
solve the linear equation for the total density T. Uniqueness requires uniform bounds on l −
l⁰ and T over all j ≥ 1 and all rapidities x. Both solutions are even in x, and l − l⁰ and T
depend real analytically on b in the uniform norm. The hole density H = qT satisfies 0 < Hⱼ <
Tⱼ ≤ aⱼ.

Paper: thermal/06_hyperbolic.tex:56-66 (lem:halfline).
Equation labels: eq:bounds.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.HalfLineEquilibrium

/-- For Δ = 1 the rapidity x ranges over ℝ and t = 1. The solution has ∂_b lⱼ = 4πTⱼ, with row j =
n + 1 stored at (n,x) in the space of bounded continuous functions. -/
alias isotropic_equilibrium := XXZ.Source.Gibbs.TBA.Main.lemma_4_1_isotropic

/-- For Δ > 1 the rapidity has period 2π and t = arcosh Δ. The derivative ∂_b lⱼ = 4π sinh(t) Tⱼ
and the bound on |lⱼ − lⱼ⁰| both contain the factor sinh(t). -/
alias easy_axis_equilibrium := XXZ.Source.Gibbs.TBA.Main.lemma_4_1_easyAxis

end XXZ.StringHypothesis.Chapter04.HalfLineEquilibrium
end
