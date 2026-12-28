import XXZProofs.Chapter01
import Batteries.Tactic.Alias

/-!
# Corollary 1.3. Exponential accuracy at fixed discarded fraction

For 0 < ε < 1, disjoint strings cover at least a fraction 1−ε of the physical roots with
deviation at most exp(−cL) with probability tending to one. At fixed parameters and matching
field, c > 0 is chosen before the admissible bases, root lists and sector sequences. The same
c works for the full Gibbs law and for every conditioning with M_L/L → ν.

Paper: thermal/01_statement.tex:195-200 (cor:fraction).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter01.ExponentialAccuracy

/-- For |Δ| = 1 and 0 < ν ≤ 1/2 the matching field gives a positive rate for the linear weight.
Each length j uses the heights 2k−j−1. -/
alias exponential_accuracy_isotropic := XXZ.Source.Gibbs.TBA.Bridge.Six.corollary_1_3_isotropic

/-- For Δ > 1 take t = arcosh Δ. The deviation uses distance modulo 2π, and open ends count each
reflected pair of strings only once. -/
alias exponential_accuracy_easy_axis := XXZ.Source.Gibbs.TBA.Bridge.Six.corollary_1_3_easyAxis

/-- For 0 < α ≤ 1/2 the rate applies to all listed types together. If α is rational, every length
must satisfy the prescribed choice of basis and polynomials. -/
alias exponential_accuracy_easy_plane := XXZ.Source.Gibbs.TBA.Bridge.Six.corollary_1_3_easyPlane

/-- For 1/2 < α < 1 match the field at Δ = cos(πα) and impose any rational selection at α. The
string lengths come from 1−α and their heights include the π shift. -/
alias exponential_accuracy_obtuse_angle := XXZ.Source.Gibbs.TBA.Bridge.Six.corollary_1_3_easyPlane_large_original

end XXZ.StringHypothesis.Chapter01.ExponentialAccuracy
end
