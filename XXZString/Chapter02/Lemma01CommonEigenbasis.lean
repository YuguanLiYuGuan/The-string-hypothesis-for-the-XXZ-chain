import XXZProofs.Chapter02
import Batteries.Tactic.Alias

/-!
# Lemma 2.1. A common eigenbasis and Baxter’s T–Q equation

For L ≥ 2 and 0 ≤ M ≤ L, the transfer matrices τ(u) have a common orthonormal basis in the
sector N = M for either boundary condition and any real site shifts ξ. One sequence of regular
Bethe data yields the whole basis and the associated projective polynomials [Q], allowing a
drop in degree. The open-chain T–Q equation retains the factor ϕ(2u+η) multiplying the
eigenvalue, so it also applies at zeros of this factor.

Paper: thermal/02_spectrum.tex:79-96 (lem:Q).
Equation labels: eq:TQ.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter02.CommonEigenbasis

/-- For the sinh, sin and linear weights the scale parameter z is respectively 1, i and 0. For
open ends the real parameters b and d denote g₊ and g₋. When ξ = 0 the same vectors
diagonalize the reduced Hamiltonian. -/
alias common_eigenbasis_and_baxter_equation := XXZ.Source.FiniteChain.BetheFrame.Inhomogeneous.lemma_2_1

/-- Given a nonzero common eigenvector with eigenvalue function f, some column i of the limiting
basis has wᵢ = f and supplies a nonzero real solution Qᵢ of its T–Q equation. -/
alias real_solution_for_joint_eigenvalue := XXZ.Source.FiniteChain.BetheFrame.Inhomogeneous.JointBasis.real_solution

/-- When all shifts vanish and ϕ(η) ≠ 0, the lifted vector from each column is an eigenvector of
the reduced Hamiltonian with a real eigenvalue at Δ = ϕ′(η). -/
alias energy_of_homogeneous_eigenvector := XXZ.Source.FiniteChain.BetheFrame.Inhomogeneous.JointBasis.energy

end XXZ.StringHypothesis.Chapter02.CommonEigenbasis
end
