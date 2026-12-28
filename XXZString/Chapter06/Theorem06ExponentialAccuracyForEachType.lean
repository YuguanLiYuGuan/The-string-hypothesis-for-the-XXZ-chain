import XXZProofs.Chapter06
import Batteries.Tactic.Alias

/-!
# Theorem 6.6. Exponential accuracy for each fixed type

For Δ ≥ 1 or irrational α, use the same disjoint strings as in Theorem 6.3. Fix a type j and a
compact interval K avoiding 0 and, on the circle, π. The probability that any selected string
of type j in K has deviation greater than exp(−c(j,K)L) tends to zero. The positive exponent
depends on the fixed type and interval and can be chosen before the probability law and the
sequence h_L.

Paper: thermal/13c_distinct.tex:281-289 (thm:fixed).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter06.ExponentialAccuracyForEachType

/-- For the isotropic chain, fix j ≥ 1 and K in the allowed real centre space. The bound applies
to every selected string of length j with centre in K on an event whose probability tends to
one. -/
alias isotropic_accuracy_for_each_type := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_isotropic

/-- For Δ > 1, the deviation uses distance modulo 2π. For each fixed j and allowed interval on the
circle, a positive exponent controls all selected strings of that type there. -/
alias easy_axis_accuracy_for_each_type := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_easyAxis

/-- For irrational 0 < α ≤ 1/2 the exponent is indexed by the listed type and the two endpoints of
K. The choice of strings works for every fixed such triple. -/
alias irrational_angle_accuracy_for_each_type := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_irrational

/-- For irrational 1/2 < α < 1, index types by the table for 1 − α. The exponential estimate uses
the lengths and heights transformed back to the original angle α. -/
alias irrational_angle_above_half_accuracy_for_each_type := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_deterministic_irrational_large

end XXZ.StringHypothesis.Chapter06.ExponentialAccuracyForEachType
end
