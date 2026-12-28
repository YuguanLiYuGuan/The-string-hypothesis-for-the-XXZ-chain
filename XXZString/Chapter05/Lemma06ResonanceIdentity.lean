import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Lemma 5.6. The operator identity at resonance

Fix the chain length, sector and boundary at a reduced rational angle α = p/s. Vary the
anisotropy at fixed boundary to select a basis in which M₀ = (1 + 𝔪)I and N_* is diagonal. At
points where Q(w − η₀) ≠ 0, the eigenvalue of N_* is (1 − 𝔪)𝔭ₛ P_Q with P_Q = Q′(w − η₀)/Q(w −
η₀). At resonance N_* vanishes as an operator.

Paper: thermal/11_resonance.tex:43-62 (lem:identity).
Equation labels: eq:N, eq:NP.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.ResonanceIdentity

/-- In the basis obtained by varying the anisotropy, the first derivative of the matrix M acts
diagonally. The identity for N_* retains the factor Q(w − η₀) until its nonvanishing permits
division. -/
alias identity_at_fixed_boundary := XXZ.Source.Gibbs.TBA.Bridge.Steps.angle_identity

/-- For each basis vector, the eigenvalue of N_* is the limit of the product formula as the
spectral shift tends to zero through nonzero complex values. This also determines the
eigenvalue at a zero of Q. -/
alias diagonal_value_at_baxter_zeros := XXZ.Source.Gibbs.TBA.Bridge.Steps.angle_diagonal

/-- For every length L with M ≤ L, the prescribed basis satisfies the identity with Q multiplied
through. The conclusion includes M₀, the diagonal action of the first derivative and the
vanishing of N_* at resonance. -/
alias identity_in_the_prescribed_basis := XXZ.Source.Gibbs.TBA.Bridge.Steps.identity_chain

end XXZ.StringHypothesis.Chapter05.ResonanceIdentity
end
