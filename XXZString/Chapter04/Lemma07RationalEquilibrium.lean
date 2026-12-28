import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Lemma 4.7. Equilibrium for rational angles

For rational 0 < α ≤ 1/2 let J be the terminal row. For any real b and z the solution is
unique up to null sets among families with l − l⁰ in L² ∩ L∞ and T in L² on each row. The
solutions depend real analytically on (b,z), with Tⱼ > 0 and ∂_b lⱼ = 4π sin(t) σⱼTⱼ. On
compact sets of angles the bounds on T and H are independent of J.

Paper: thermal/08_easyplane.tex:94-106 (lem:plane).
Equation labels: eq:planebounds.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.RationalEquilibrium

/-- Choose the constants before the angle α and the stopping row J. The theorem gives existence,
almost everywhere uniqueness, analyticity of l − l⁰, T and H in Lᵖ for 1 ≤ p ≤ ∞, and bounds
in L¹ and L∞. -/
alias finite_equilibrium := XXZ.Source.Gibbs.TBA.Main.lemma_4_5

/-- For nonnegative bounded continuous integrable input, iterate across rows r through t with no
interchange before t. If t ends the run, the first component increases to the value obtained
by elimination and satisfies a convolution bound. -/
alias monotone_iteration_on_a_run := XXZ.Source.Gibbs.TBA.Plane.Direct.actual

/-- Back substitution bounds Tⱼ from below by a strictly positive convolution with Hⱼ₋₁. For j =
1, the point mass at row zero gives the kernel s_α itself. -/
alias bounds_by_back_substitution := XXZ.Source.Gibbs.TBA.Plane.Direct.backsub

end XXZ.StringHypothesis.Chapter04.RationalEquilibrium
end
