import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Proposition 4.11. Equilibrium and rational approximation at irrational angles

For irrational 0 < α < 1/2 every row is ordinary and the equilibrium solution is unique for
all real b,z. Along any rational approximation, l, T, H and ρ converge locally uniformly in
rapidity on each fixed row, with L¹ convergence for the last three. For z ≤ 0 the total
particle mass also converges and equals 1/2 + ∂_z p in the limit. No Diophantine condition is
needed.

Paper: thermal/08_easyplane.tex:644-664 (prop:irrational).
Equation labels: eq:irrclass, eq:irrmass.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.IrrationalEquilibrium

/-- The solution has admissible densities and a common bound for the uniform and L² norms of lⱼ −
lⱼ⁰ over all positive rows. Uniqueness in the equilibrium class and the pressure formula hold
for every real field. -/
alias irrational_equilibrium := XXZ.Source.Gibbs.TBA.Main.irrational_solution_by_compactness

/-- For any angles in (0,1/2] tending to the irrational limit at fixed b,z, each fixed row is
eventually ordinary. Its solution converges along the full sequence, locally uniformly for all
four functions and in L¹ for T, H and ρ. -/
alias convergence_on_each_fixed_row := XXZ.Source.Gibbs.TBA.Main.irrational_compactness

/-- For rational approximants and z ≤ 0, the pressures, particle masses and energies converge. The
series of masses weighted by the string lengths sums to 1/2 + ∂_z p, and ∂_b p equals minus
the limiting energy. -/
alias pressure_mass_and_energy_limits := XXZ.Source.Gibbs.TBA.Main.irrational_physical_limit

/-- For every positive row j and every real Fourier frequency κ, the ordinary jump identity gives
2σⱼ times the Fourier transform of ρⱼ. This identity holds for arbitrary real b and z. -/
alias irrational_jump_identity := XXZ.Source.Gibbs.TBA.Main.irrational_row_jump

end XXZ.StringHypothesis.Chapter04.IrrationalEquilibrium
end
