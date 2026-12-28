import XXZProofs.Chapter07
import Batteries.Tactic.Alias

/-!
# Theorem 7.3. The Bethe–Takahashi equations

For real b and z ≤ 0 put ℓᵢ = log((Tᵢ − ρᵢ)/ρᵢ) and Rᵢ = log(1 + exp(−ℓᵢ)). For each fixed i
the density and logarithmic series converge absolutely in L¹ and L∞ respectively, and the
pressure series converges absolutely in ℝ. The converse assumes integrability in each row, 0 <
ρᵢ < Tᵢ almost everywhere and a common bound on |ℓᵢ − ℓᵢ⁰|. Lean proves the two equivalences
separately, then uniqueness identifies the equilibrium densities almost everywhere and hence
determines the pressure integrals.

For a run without an interchange, consecutive logarithms telescope. The bound below retains
the initial length u₀. The proof of absolute convergence also uses a sum across interchanges.

Paper: thermal/14o_scattering.tex:119-137 (thm:coupled).
Equation labels: eq:coupledD, eq:coupledL, eq:coupledP.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter07.BetheTakahashiEquations

/-- At Δ = 1 the equilibrium equations give the coupled equations for every i ≥ 1 and every real
rapidity. The driving term in the logarithmic equation is 4πb aᵢ − zi, and the pressure is
−z/2 plus the sum of the integrals of aⱼ Rⱼ. -/
alias isotropic_bethe_takahashi_equations := XXZ.Source.Gibbs.TBA.Main.thm_7_1_isotropic

/-- At Δ > 1 the convolutions and pressure integrals are on the circle. With t = arcosh Δ the
driving term is 4πb sinh(t) aᵢ − zi. -/
alias easy_axis_bethe_takahashi_equations := XXZ.Source.Gibbs.TBA.Main.thm_7_1_easyAxis

/-- For 0 < α ≤ 1/2 the equilibrium solution gives the coupled equations and pressure with both
terminal types counted separately. The density equation has σᵢTᵢ on the left, while the sums
for ℓᵢ and the pressure carry the sign σⱼ. -/
alias easy_plane_bethe_takahashi_equations := XXZ.Source.Gibbs.TBA.Main.thm_7_1_easyPlane

/-- For admissible densities on the line the two equations are separately equivalent almost
everywhere to their nearest-neighbour forms. The density equation on the nearest-neighbour
side includes a uniform bound on the integrals of Tᵢ − ρᵢ. -/
alias isotropic_equivalence_with_nearest_neighbours := XXZ.Source.Gibbs.TBA.Main.thm_7_1_equivalence_isotropic

/-- On the circle the density equivalence includes the uniform bound on hole masses. The
logarithmic equivalence uses t = arcosh Δ and the common bound relative to the reference
solution. -/
alias easy_axis_equivalence_with_nearest_neighbours := XXZ.Source.Gibbs.TBA.Main.thm_7_1_equivalence_easyAxis

/-- The coupled density equation includes absolute L¹ summability in each row. When the table
terminates, the density equivalence recovers equal terminal totals and the logarithmic
equivalence recovers ℓ₊ + ℓ₋ = −sz. -/
alias easy_plane_equivalence_with_nearest_neighbours := XXZ.Source.Gibbs.TBA.Main.thm_7_1_equivalence_easyPlane

/-- In the stated class, satisfying both coupled equations is equivalent to equality almost
everywhere with the equilibrium T and ρ in every listed type. Thus replacing the candidate
densities by equilibrium densities preserves each pressure integral. -/
alias easy_plane_uniqueness_from_coupled_equations := XXZ.Source.Gibbs.TBA.Main.thm_7_1_unique_easyPlane

/-- The logarithm of 1 + v²/(u(u+2v)) is the difference of the logarithms at consecutive lengths u
and u+v. -/
alias difference_of_consecutive_logarithms := XXZ.Source.Run.logarithm_difference

/-- For a run starting at u₀ with common increment v, the sum of the L∞ norms of Rⱼ is at most C
log(1 + v/u₀). The same C gives the difference bound in every ordinary row. -/
alias row_and_run_bounds_for_the_logarithmic_series := XXZ.Source.Run.consecutive_logarithm_bounds

end XXZ.StringHypothesis.Chapter07.BetheTakahashiEquations
end
