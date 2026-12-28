import XXZProofs.Chapter02
import Batteries.Tactic.Alias

/-!
# Proposition 2.3. Selection of the Baxter polynomial

Fix a sector and the sinh weight with 0 < t₀ < π and t₀/π = p/s in lowest terms. At a
nonresonant boundary the eigenvalue determines [Q], and the basis and real polynomials admit
real analytic branches in t near t₀. At resonance hold t₀ fixed and perturb the twist φ or the
left field g₋. All columns in the chosen sector use a common sequence of boundary parameters.

Paper: thermal/02_spectrum.tex:373-388 (p:selection).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter02.BaxterPolynomialSelection

/-- At a nonresonant boundary, any second family of nonzero T–Q solutions with the same eigenvalue
functions differs from the given coefficients by one nonzero scalar per column. -/
alias uniqueness_of_projective_solution := XXZ.Source.FiniteChain.BetheFrame.unique_columns_tq

/-- For each nonresonant column and Re u ≠ 0, at least one of Q(2u−it₀) and Q(2u+it₀) is nonzero. -/
alias adjacent_values_cannot_both_vanish := XXZ.Source.Gibbs.Inversion.Reorder.Fusion.Selection.Fixed.adjacent

/-- For either boundary condition, choose bases in every sector that meet the rational-angle
prescription and are simultaneous limits of regular Bethe data. For open ends the eigenvalue
argument changes to −u−it₀ when the order of the ends is exchanged. -/
alias existence_of_prescribed_bases := XXZ.Source.FiniteChain.BetheFrame.AFL.attained_frames

/-- At periodic resonance a sequence of nonresonant twists tends to φ with t₀ fixed. The basis
vectors and normalized polynomial coefficients converge simultaneously in the fixed sector,
and the limiting data still admit regular Bethe approximations. -/
alias common_twist_limit_at_resonance := XXZ.Source.FiniteChain.BetheFrame.AFL.resonant_periodic

end XXZ.StringHypothesis.Chapter02.BaxterPolynomialSelection
end
