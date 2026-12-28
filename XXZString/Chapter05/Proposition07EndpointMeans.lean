import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Proposition 5.7. Endpoint means and comparison of weighted trace norms

Let α = p/s be reduced and w = x + i(π + y) with x ≠ 0 and |y| < π/s. For sectors with M/L → ν
= 1/2 + ∂_z p ∈ (0,1/2], the mean absolute deviation of M₁′/(rL) from 𝔪μ₀ + μₛ tends to zero.
The weighted trace norm estimate for N_* uses the combination 𝓟(w) = (U_lim + μₛ − μ₀)/2. The
multiplier 𝔪 may depend on the chain length.

Paper: thermal/11_resonance.tex:138-170 (prop:m1).
Equation labels: eq:m1limit, eq:sand, eq:Nav, eq:sum, eq:targetP.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.EndpointMeans

/-- In the basis obtained by varying the angle at fixed boundary, the Gibbs mean of the absolute
error in the normalized first derivative tends to zero for the matching field z. -/
alias first_derivative_in_sector_mean := XXZ.Source.Gibbs.TBA.Bridge.Steps.angle_returns

/-- Given a common bound for b, Δ and the boundary fields in absolute value, one constant compares
the two sector density matrices and their weighted trace norms for all lengths, sectors and
operators. -/
alias compare_sector_trace_norms := XXZ.Source.Gibbs.TBA.Bridge.Steps.sector_compare

/-- In the prescribed basis the normalized diagonal entries of N_* converge in mean absolute error
to the stated combination of endpoint means. The accompanying algebraic identity factors this
combination as (1 − 𝔪)(U_lim + μₛ − μ₀)/2. -/
alias diagonal_mean_of_the_resonance_operator := XXZ.Source.Gibbs.TBA.Bridge.Steps.nav_chain

/-- For a complete table and terminal data 𝓘ₛ, the endpoint expression (U_lim + μₛ − μ₀)/2 equals
𝓟(w) evaluated with the terminal density W = T_J − ρ₊ − ρ₋. -/
alias terminal_formula_for_endpoint_means := XXZ.Source.Gibbs.TBA.Bridge.Steps.target_chain

end XXZ.StringHypothesis.Chapter05.EndpointMeans
end
