import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Lemma 3.7. Localization of the shift derivative

Differentiate the first factor in the direction of passage and take the bulk expectation of
the insertion on ℓ+1 spins. As ℓ grows this expectation tends exponentially to d_D, which is
independent of the direction, holomorphic in x+iy and real analytic in (b,z). For n ≥ 2 each
entry of the shift derivative divided by n differs from d_D times the corresponding product
entry by O(√(log n/n)) in the free Gibbs norm, with the same estimate for the adjoint.

Paper: thermal/04_inversion.tex:382-402 (lem:insertion).
Equation labels: eq:local, eq:der.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.ShiftDerivative

/-- For a reached row at 0 < α ≤ 1/2, the entry and its adjoint satisfy the summed norm bound on
each compact set with x ≠ 0 and |y| < πδ̃. The row phase enters the local operator. -/
alias shift_derivative_easy_plane := XXZ.Source.Gibbs.TBA.Bridge.Steps.Insertion.pass_plane_sum

/-- At Δ > 1 and D ≥ 2, dSin denotes d_D for the sine weight. One constant works for both
directions and all lengths n ≥ 2 on compact sets with sin x ≠ 0 and |y| < arcosh Δ. -/
alias shift_derivative_easy_axis := XXZ.Source.Gibbs.TBA.Bridge.Steps.Insertion.pass_easyAxis_sum

/-- At Δ = 1 and D ≥ 2, dRat denotes d_D for the linear weight. Both free norms are evaluated at
the same b,z as the bulk expectation, with |y| < 1 and x ≠ 0. -/
alias shift_derivative_isotropic := XXZ.Source.Gibbs.TBA.Bridge.Steps.Insertion.pass_isotropic_sum

/-- For a fixed allowed easy-plane row and spectral point x+iy, the bulk limit d_D is jointly real
analytic in b and z on the entire real parameter plane. -/
alias joint_real_analyticity_in_the_gibbs_parameters := XXZ.Source.Gibbs.TBA.Bridge.dMean_analytic_joint

end XXZ.StringHypothesis.Chapter03.ShiftDerivative
end
