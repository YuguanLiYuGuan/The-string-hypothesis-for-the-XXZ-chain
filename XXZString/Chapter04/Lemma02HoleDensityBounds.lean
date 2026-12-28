import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Lemma 4.2. Lower bounds for the hole density

The equations of Lemma 4.1 give a positive lower bound for Hⱼ as the string length j grows. At
Δ = 1 the bound holds on each compact set of rapidities, with a constant and a threshold that
can depend on that set. At Δ > 1 one bound covers the whole rapidity circle.

Paper: thermal/06_hyperbolic.tex:109-113 (lem:lower).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.HoleDensityBounds

/-- For a given solution and compact K ⊆ ℝ, choose c > 0 and j₀ so that Hⱼ(x) ≥ c/j² for every j ≥
j₀ and x ∈ K. -/
alias isotropic_hole_bound_for_large_lengths := XXZ.Source.Gibbs.TBA.Main.lemma_4_2_isotropic

/-- For Δ > 1 and t = arcosh Δ, some c > 0 and j₀ give Hⱼ(x) ≥ c/j for every j ≥ j₀ and every x on
the circle. -/
alias easy_axis_hole_bound_for_large_lengths := XXZ.Source.Gibbs.TBA.Main.lemma_4_2_easyAxis

/-- Decreasing the constant on K extends the estimate to every j ≥ 1. The function fill(lⱼ) is the
hole fraction qⱼ, so the product with Tⱼ is Hⱼ. -/
alias isotropic_hole_bound_for_all_lengths := XXZ.Source.Gibbs.TBA.lemma_4_2_isotropic_all

/-- Compactness of the rapidity circle and positivity on the finitely many initial rows give one c
> 0 with jHⱼ(x) ≥ c for all j ≥ 1 and all x. -/
alias easy_axis_hole_bound_for_all_lengths := XXZ.Source.Gibbs.TBA.lemma_4_2_easyAxis_all

end XXZ.StringHypothesis.Chapter04.HoleDensityBounds
end
