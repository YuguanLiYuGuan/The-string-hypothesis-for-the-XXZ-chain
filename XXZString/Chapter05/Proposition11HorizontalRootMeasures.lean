import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Proposition 5.11. Root measures on horizontal lines in the easy plane

Take 0 < α ≤ 1/2, M/L → ν ∈ (0,1/2] and ∂_z p = ν − 1/2. At an ordinary exit edge the
difference between the line measures at t_U − t and t_U + t is ρⱼ dx. At a rational angle
subtracting W/2 from both terminal expressions gives the two densities ρ₊ and ρ₋ separately.
These line measures determine the weak limit and yield convergence in probability for the full
sequence.

Paper: thermal/13_matching.tex:22-48 (prop:matching).
Equation labels: eq:jump, eq:terminal.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.HorizontalRootMeasures

/-- For every ordinary row, write the exit relation as the measure below the edge equalling the
measure above it plus ρⱼ dx. The reflected entrance has the opposite jump. -/
alias ordinary_exit_and_entrance_jumps := XXZ.Source.Gibbs.TBA.Bridge.Steps.jump_plane

/-- With the prescribed basis at a reduced rational angle, the two terminal lines have densities
ρ₊ and ρ₋, as do their reflections in the corresponding order. The lines at π − t and π + t
carry no mass. -/
alias terminal_line_measures := XXZ.Source.Gibbs.TBA.Bridge.Steps.terminal_plane

/-- For α = p/s in lowest terms and the prescribed basis, every continuous real test function in
the compactifying coordinate gives convergence in probability to the equilibrium measure
including both terminal species. -/
alias rational_weak_convergence_in_probability := XXZ.Source.Gibbs.TBA.Original.prob_rational

/-- For irrational α and a fixed common eigenbasis with the required Baxter functions, the
normalized root integrals converge in probability to those of the equilibrium measure formed
from all ordinary rows. -/
alias irrational_weak_convergence_in_probability := XXZ.Source.Gibbs.TBA.Original.prob_irrational

end XXZ.StringHypothesis.Chapter05.HorizontalRootMeasures
end
