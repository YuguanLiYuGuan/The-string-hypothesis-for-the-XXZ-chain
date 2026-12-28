import XXZProofs.Chapter04
import Batteries.Tactic.Alias

/-!
# Proposition 4.10. Particle number, energy and entropy at rational angles

Let α = p/s in lowest terms with 0 < α ≤ 1/2. Both terminal species share T_J and have
densities ρ₊ and ρ₋.
An admissible family has 1 − 2ν′ = s∫(T_J − ρ₊ − ρ₋), and its energy follows from the first
row. The Yang–Yang bound holds for all real b,z, with equality exactly at the equilibrium
densities up to null sets. The two terminal jump identities contain the common term W/2, where
W = T_J − ρ₊ − ρ₋.

Paper: thermal/08_easyplane.tex:518-559 (prop:planemass).
Equation labels: eq:lengthrec, eq:prefix, eq:massplane, eq:planeenergy eq:planevar, eq:row,
eq:endrow, eq:commonW.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter04.PlaneVariationalPrinciple

/-- Summing through an ordinary row gives the remaining mass in terms of two adjacent hole
densities. At termination the particle densities of rows J and J + 1 represent ρ₊ and ρ₋, and
the energy is expressed using H₁. -/
alias particle_mass_and_energy := XXZ.Source.Gibbs.TBA.Main.particle_number_energy

/-- For every admissible family the entropy series converges. Equality holds precisely when T and
ρ agree almost everywhere with the equilibrium values for each species. The field restriction
z ≤ 0 applies only to irrational α. -/
alias easy_plane_variational_principle := XXZ.Source.Gibbs.TBA.Main.yang_yang_easyPlane

/-- For a complete table the terminal mass and first-row energy give ν = 1/2 + ∂_z p and e = −∂_b
p at every real b and z. -/
alias equilibrium_mass_and_energy := XXZ.Source.Gibbs.TBA.Plane.Direct.mass_energy_via_rows

/-- At each real frequency the two initial X values vanish. The ordinary row identity recovers
twice the signed particle density in Fourier variables, and the two terminal identities
involve 2T_J − H_J and H_J. -/
alias ordinary_and_terminal_jump_identities := XXZ.Source.Gibbs.TBA.Main.equations_4_35_4_36

end XXZ.StringHypothesis.Chapter04.PlaneVariationalPrinciple
end
