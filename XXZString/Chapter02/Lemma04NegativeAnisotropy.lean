import XXZProofs.Chapter02
import Batteries.Tactic.Alias

/-!
# Lemma 2.4. Negative anisotropy

The staggered involution V sends the reduced Hamiltonian at Δ to its negative at −Δ, changing
φ to φ+πL or g₊ and g₋ to their negatives. The transfer matrix identities use the reflected
parameter −u and η′ = iπ−η for sinh or η′ = π−η for sin. At Δ = −1 the proof conjugates the
matrices with linear weights directly. A subsequent reversal of all spins can replace M by L−M
while preserving the reduced energy.

Paper: thermal/02_spectrum.tex:469-487 (lem:negative).
Equation labels: eq:negtau.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter02.NegativeAnisotropy

/-- On N = M, the half-period identity for the weight relates the two periodic transfer matrices
by conjugation with V, a twist shift of πL and a factor (−1)ᴹ. -/
alias periodic_transfer_matrix_conjugation := XXZ.Source.Gibbs.Q.Generic.ABA.Limit.Negative.Period.periodic_physical

/-- For either site order, reflecting the spectral parameter and negating both end fields gives
the negative of the conjugated open transfer matrix. -/
alias open_transfer_matrix_conjugation := XXZ.Source.Gibbs.Q.Generic.ABA.Limit.Negative.Period.open_fields

/-- If ψ is supported in N = M and has eigenvalue function f at the reflected anisotropy
parameter, Vψ has eigenvalue (−1)ᴹ f(−u) for periodic ends and −f(−u) for open ends. -/
alias transfer_eigenvector_after_conjugation := XXZ.Source.Gibbs.TBA.Bridge.LinesAxis.tau_altZ

/-- For prescribed data at t/π = k/s with k ≤ s and sinh(it) ≠ 0, reflection gives prescribed data
at (s−k)/s. Each transformed polynomial is determined up to a nonzero scalar. -/
alias selection_under_angle_reflection := XXZ.Source.Gibbs.Inversion.Reorder.Fusion.Selection.flip_prescribed

end XXZ.StringHypothesis.Chapter02.NegativeAnisotropy
end
