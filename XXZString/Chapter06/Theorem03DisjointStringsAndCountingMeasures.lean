import XXZProofs.Chapter06
import Batteries.Tactic.Alias

/-!
# Theorem 6.3. Disjoint strings and their counting measures

Let J ≠ 0 and M_L/L → ν with 0 < ν ≤ 1/2. Under the conditional Gibbs law, every deterministic
h_L → ∞ with h_L/L → 0 admits a choice of disjoint strings with deviation at most exp(−h_L)
and o(L) unassigned physical roots in probability. For each fixed type j, the available and
occupied counting measures divided by rL converge weakly in probability on the whole physical
centre space to Tⱼ(x) dx and ρⱼ(x) dx, respectively. With open ends r = 2, so division by L
doubles both densities on the positive half.

At rational angles, the three declarations beginning with uniform_rational_rate choose the
exponent before the basis and the roots. The earlier versions for a fixed basis remain available.

Paper: thermal/13b_precision.tex:293-310 (thm:strong).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter06.DisjointStringsAndCountingMeasures

/-- At Δ = 1, strings of type j have length j and heights 2k − j − 1 for 1 ≤ k ≤ j. The theorem
supplies the matching field z and both weak limits on the real line or its positive half. -/
alias isotropic_strings_and_global_limits := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_global_isotropic

/-- At Δ > 1, set t = arcosh Δ and read centres modulo 2π. The limits for each j ≥ 1 hold on the
full circle for periodic ends and on (0,π) for open ends. -/
alias easy_axis_strings_and_global_limits := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_global_easyAxis

/-- For irrational 0 < α ≤ 1/2, each listed type has its own length and heights. One choice gives
the occupied limits for every fixed type, and the available limits hold independently of that
choice. -/
alias irrational_angle_strings_and_global_limits := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_global_irrational

/-- For α = p/s in lowest terms with 0 < α ≤ 1/2, use the prescribed joint basis and roots. On
each fixed compact interval away from 0 one exponent c > 0 works for every type with
probability tending to one. The terminal types may share available positions. -/
alias rational_angle_strings_and_global_limits := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_global_rational

/-- For irrational 1/2 < α < 1, obtain the densities from the table at 1 − α with parameter −b.
The assignment and the counts use the root coordinates at α. -/
alias irrational_angle_above_half_strings_and_global_limits := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_global_irrational_large

/-- For 1 − α = p/s in lowest terms and 1/2 < α < 1, impose the prescribed choice at 1 − α on the
reflected roots. The global measures count the positions at α, with each terminal type counted
separately. -/
alias rational_angle_global_limits_with_reflected_roots := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_global_rational_large

/-- For α = p/s in lowest terms and 1/2 < α < 1, the prescribed choice can be made directly at α.
Every such choice gives the global limits with equilibrium densities evaluated at 1 − α and
−b. -/
alias rational_angle_global_limits_with_original_roots := XXZ.Source.Gibbs.TBA.Bridge.Six.joint_global_rational_large_original

/-- For 0 < α ≤ 1/2, choose c for each interval before B, w, P and the sequence h. The same
assignment satisfies the exponential estimate and gives the occupied limits. -/
alias uniform_rational_rate_and_both_global_limits := XXZ.Source.RationalLimits.joint_global_rational_uniform

/-- For 1/2 < α < 1 the reflected prescription at 1 − α admits the same order of quantifiers. Both
measures use the physical centres at α. -/
alias uniform_rational_rate_with_reflected_roots := XXZ.Source.RationalLimits.joint_global_rational_large_uniform

/-- For 1/2 < α < 1 prescribe the basis at α. The change of variables uses −b and 1 − α for the
equilibrium equations. The exponent works for every admissible basis at α. -/
alias uniform_rational_rate_with_original_roots := XXZ.Source.RationalLimits.joint_global_rational_large_original_uniform

end XXZ.StringHypothesis.Chapter06.DisjointStringsAndCountingMeasures
end
