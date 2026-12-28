import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Proposition 3.6. Exponential estimates for the product and the last row

For L ≥ 2 and ε ≤ M/L ≤ 1−ε, fix an allowed row and a compact set K in its spectral region.
The normalized product p_D = F(0,D) F(1,D+1)/(ϖ₀ϖ_D) satisfies E_M sup_K |p_D−1| ≤ C exp(−γL).
The supremum is taken for each sampled eigenvector before averaging. At a rational angle the
last row admits a second estimate with the same constants.

Paper: thermal/04_inversion.tex:267-279 (prop:p).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.ProductAndLastRow

/-- For 0 < α ≤ 1/2 fix a reached row j and take K where x ≠ 0 and |y| < πδ̃. The variable in K is
x+iy, before the row phase is added. -/
alias product_estimate_easy_plane := XXZ.Source.Gibbs.TBA.Bridge.Steps.mean_sup_uniform_plane_all_lengths

/-- At Δ = 1 the product estimate holds for every fixed D ≥ 2 and compact K in |y| < 1 with x ≠ 0,
for both periodic and open ends. -/
alias product_estimate_isotropic := XXZ.Source.Gibbs.TBA.Bridge.Steps.mean_sup_uniform_isotropic_all_lengths

/-- At Δ > 1 use any fixed D ≥ 2 and compact K in |y| < arcosh Δ with sin x ≠ 0. The exponential
constants can be chosen independently of the twist. -/
alias product_estimate_easy_axis := XXZ.Source.Gibbs.TBA.Bridge.Steps.mean_sup_uniform_easyAxis_all_lengths

/-- For reduced α = p/s in (0,1/2], the final row has D = s. On compact subsets of |y| < π/s with
x ≠ 0, the expectations of both sup_K |p_s−1| and sup_K |F(1,s)/ϖ₀| decay exponentially. -/
alias last_row_estimates_at_rational_angle := XXZ.Source.Gibbs.TBA.Bridge.Steps.mean_sup_uniform_last_row_all_lengths

end XXZ.StringHypothesis.Chapter03.ProductAndLastRow
end
