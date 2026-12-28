import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Proposition 5.10. The difference of the endpoint means and the limiting potential

Let α = p/s in lowest terms with 0 < α ≤ 1/2.
Write W = T_J − ρ₊ − ρ₋ and w = x₀ + i(π + y) with |y| < π/s. For x₀ ≠ 0 and all real b,z,
integrating W against the hyperbolic tangent gives μ₀ − μₛ. For each weak limit selected under
the matching sector law, the two shifted potentials satisfy the formula with one additive
constant throughout the strip, including x₀ = 0. This pointwise equality concerns the limiting
potential V and gives no pointwise convergence claim for V_L.

Paper: thermal/12_endpoints.tex:229-255 (prop:odd).
Equation labels: eq:odd, eq:primitive, eq:abs.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.TerminalPotential

/-- For a reduced rational angle the terminal row has fusion dimension s. The difference μ₀ − μₛ
is the integral of W(u) times (s/2) tanh(s(w − iπ − u)/2) over ℝ. -/
alias endpoint_difference_as_an_integral := XXZ.Source.Gibbs.TBA.Bridge.Steps.terminal_mu

/-- At b = 0 and every real x,z, the terminal combination W(x) is −tanh(z/2) times the kernel K at
parameter 1/s. Here s is the sum of the terminal lengths. -/
alias terminal_density_at_b_zero := XXZ.Source.Gibbs.TBA.Plane.WE_zero_profile

/-- Use the prescribed basis and M/L → ν = 1/2 + ∂_z p ∈ (0,1/2]. Each extracted weak limit μ has
no atoms and has integrable potential kernels. One constant c works for all points and both
signs in V(w ∓ η₀) = (𝓗(w) ± 𝓘ₛ(x₀,y))/2 − G(w − iπ) + c. -/
alias pointwise_potential_for_both_signs := XXZ.Source.Gibbs.TBA.Bridge.Steps.prop510_abs

end XXZ.StringHypothesis.Chapter05.TerminalPotential
end
