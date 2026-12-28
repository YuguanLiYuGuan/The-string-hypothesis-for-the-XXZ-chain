import XXZProofs.Chapter02
import Batteries.Tactic.Alias

/-!
# Proposition 2.6. Fused transfer matrices

For integers i < j put m = j−i−1 and v = uᵢ. The periodic transfer matrix with twist and the
open double-row transfer matrix with the two diagonal boundary factors act on each joint
eigenvector by F(i,j) as a meromorphic identity. When m = 0 the operator is ϖᵢ times the
identity.

Paper: thermal/02_spectrum.tex:655-682 (p:fusion).
Equation labels: eq:fuse.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter02.FusedTransferMatrices

/-- Given a homogeneous joint basis and its polynomials, the normalized fused matrix acts by
F(i,i+m+1) on every column for every integer i and natural number m. -/
alias fused_action_on_joint_eigenvectors := XXZ.Source.Gibbs.TBA.IntegerGrid.fusion

/-- For any given common orthonormal basis in the stated regime, there exist polynomial
coefficients satisfying the T–Q equation, the determinant identities and the fused eigenvalue
formula. -/
alias polynomials_for_a_given_joint_basis := XXZ.Source.Gibbs.TBA.IntegerGrid.paperJoint.results

/-- For an open basis selected at a rational angle, keep its polynomial coefficients and evaluate
the selected eigenvalue function at −v−it to restore the site order. -/
alias fused_action_for_selected_open_basis := XXZ.Source.Gibbs.TBA.IntegerGrid.selected_open

/-- For a periodic basis selected at a rational angle with 0 < t < π, the same eigenvalue
functions and polynomials give the determinant identities and the fused action. -/
alias fused_action_for_selected_periodic_basis := XXZ.Source.Gibbs.TBA.IntegerGrid.selected_periodic

end XXZ.StringHypothesis.Chapter02.FusedTransferMatrices
end
