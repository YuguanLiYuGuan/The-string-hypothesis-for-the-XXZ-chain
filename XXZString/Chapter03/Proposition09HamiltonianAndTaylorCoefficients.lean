import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Proposition 3.9. The Hamiltonian and the Taylor coefficients

At zero shift the dimension-two double-row transfer matrix with centre zero is the identity,
and its first derivative gives the periodic Hamiltonian with zero twist. The ordered product
of k temperature pairs, with an optional test pair, defines a column transfer matrix W whose
simple dominant eigenvalue at zero shifts is 2 cosh(z/2). Mixed derivatives of the logarithm
of this eigenvalue recover the derivatives at b = 0 of p(b,z)+bΔ, or of d_D when the test
shift is differentiated as well.

Paper: thermal/05_column.tex:24-81 (prop:column).
Equation labels: eq:pair, eq:W, eq:cumulant.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.HamiltonianAndTaylorCoefficients

/-- For L ≥ 2 and Δ = ϕ′(η), multiplying the shift derivative at zero by 2ϕ(η) gives LΔ times the
identity minus the reduced periodic Hamiltonian at zero twist. -/
alias hamiltonian_from_shift_derivative := XXZ.Source.Gibbs.TBA.Bridge.Steps.passP_deriv

/-- For any finite ordered list of pairs and chain length L, the trace of the Lth power of W
equals the physical trace of the ordered transfer matrices with exp(z(N−L/2)) on the left. -/
alias column_trace_identity := XXZ.Source.Gibbs.TBA.Bridge.Steps.column_trace

/-- With physical weights and ϕ(η) ≠ 0, differentiate once in each of k independent temperature
variables. The result equals the kth derivative of p(b,z)+bΔ at zero for every k ≥ 0. -/
alias temperature_derivatives_of_pressure := XXZ.Source.Gibbs.TBA.Bridge.cumulant_via_cut

/-- For an admissible easy-plane test pair with Re u ≠ 0 and the stated interior condition, taking
one more derivative in the test displacement gives the kth derivative of the bulk insertion
with respect to b at zero. -/
alias temperature_derivatives_of_the_test_pair := XXZ.Source.Gibbs.TBA.Bridge.Division.column_easyPlane

end XXZ.StringHypothesis.Chapter03.HamiltonianAndTaylorCoefficients
end
