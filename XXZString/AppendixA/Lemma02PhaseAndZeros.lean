import XXZProofs.AppendixA
import Batteries.Tactic.Alias

/-!
# Lemma A.2. The phase and the zeros of 1 + Ψ

Let Ψ = exp(2πiσnP) with σ = ±1 and n > 0. On an open rectangle crossing the real axis assume
P is holomorphic, Re P′ ≥ b₀ > 0 and |P′| ≤ M₀, with |Im P| ≤ E on its real slice. The real
positions are the points x where n Re P(x) is a half-integer. Away from the boundary these
positions correspond to simple zeros of 1 + Ψ.

Paper: appendices/fus_roots.tex:58-80 (lem:phase-zeros).
Equation labels: eq:fus-away.
-/

noncomputable section
namespace XXZ.StringHypothesis.AppendixA.PhaseAndZeros

/-- For any two distinct real positions x,y in the open real slice, the derivative bound gives |x
− y| ≥ 1/(nM₀). -/
alias spacing_of_real_positions := XXZ.Source.ZeroEstimates.PhaseZero.Hyp.spacing

/-- If x is farther than E/b₀ from all four sides, then P(w) = Re P(x) has exactly one solution in
the rectangle. It is a simple zero of 1 + Ψ and satisfies |w − x| ≤ E/b₀. -/
alias simple_zero_for_each_interior_position := XXZ.Source.ZeroEstimates.PhaseZero.Hyp.position

/-- Let w be a zero of 1 + Ψ in the rectangle. If Re w is farther than M₀E/b₀² from both ends of
the real slice, exactly one real position x satisfies Re P(x) = P(w). -/
alias unique_position_for_each_interior_zero := XXZ.Source.ZeroEstimates.PhaseZero.Hyp.converse_unique

/-- If the closed disc of radius R about w lies in the rectangle and its interior contains no zero
of 1 + Ψ, then |1 + Ψ(w)| / max(1, |Ψ(w)|) ≥ min(1, nb₀R)/4. Zeros on the circumference are
allowed. -/
alias lower_bound_on_a_disc_without_interior_zeros := XXZ.Source.ZeroEstimates.PhaseZero.Hyp.away

/-- For all complex z the normalized modulus of 1 + exp(2πiz) lies between 1/2 and 2π times the
distance to the half-integers truncated at one, including the zeros. -/
alias normalized_exponential_and_distance_to_half_integers := XXZ.Source.PhaseDistance.half_integer_distance_bounds

/-- For either sign σ and n > 0, scale the distance to the levels n Re z ∈ ℤ + 1/2 by n before
truncating at one. The distance is taken in the complex plane to the real levels. -/
alias normalized_exponential_at_general_spacing := XXZ.Source.PhaseDistance.phase_distance_bounds

end XXZ.StringHypothesis.AppendixA.PhaseAndZeros
end
