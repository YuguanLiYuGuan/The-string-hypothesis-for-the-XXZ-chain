import XXZProofs.Chapter07
import Batteries.Tactic.Alias

/-!
# Proposition 7.1. Typical eigenstates and bare energy

Let M_L/L → ν with 0 < ν ≤ 1/2. Inside a sufficiently slowly shrinking window around Eψ/L = e,
each basis vector in the sector has conditional probability exp(−L(S_YY + o(1))) uniformly.
Intersecting with any event of conditional probability tending to one preserves that limit and
gives a logarithmic count per site tending to S_YY, with multiplicities. To recover Eψ/L from
the bare energy, omit roots with dist(Re w,0) < δ, take the upper limit of the error
probability as L → ∞, then let δ decrease to zero.

Paper: thermal/14_limits.tex:81-111 (prop:typical).
Equation labels: eq:bareE.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter07.TypicalEigenstatesAndBareEnergy

/-- Given the sector law and eventually positive sector partition functions, there is a positive
nonincreasing scale ε_L → 0. Every window width tending to zero and eventually at least ε_L
gives the uniform probability estimate and entropy limit for the count. -/
alias typical_state_count_in_energy_window := XXZ.Source.Gibbs.TBA.Chain.SectorLaw.count_slow

/-- For J ≠ 0 and a matching field z, integrate the isotropic bare energy 4/(1+w²) over |Re w| ≥
δ. Under the full or conditioned Gibbs law the iterated limit of the probability of error
above any fixed ε > 0 is zero. -/
alias isotropic_bare_energy_limit := XXZ.Source.Gibbs.TBA.Bridge.Steps.energy_isotropic

/-- For Δ > 1 and t = arcosh Δ, the cutoff is the distance from Re w to 0 modulo 2π. The truncated
integral uses the bare energy 2 sinh²(t)/(cosh t − cos w) and weights each finite root by
1/(rL). -/
alias easy_axis_bare_energy_limit := XXZ.Source.Gibbs.TBA.Bridge.Steps.energy_easyAxis

/-- For 0 < α ≤ 1/2 and t = πα the bare energy is 2 sin²(t)/(cosh w − cos t). At rational α the
theorem requires the prescribed joint choice of roots in each sector. -/
alias easy_plane_bare_energy_limit := XXZ.Source.Gibbs.TBA.Bridge.Steps.energy_easyPlane

/-- For 1/2 < α < 1, use the roots at α, imposing the prescribed choice at α whenever it is
rational. The cutoff |Re w| ≥ δ and the integral both use the original coordinates. -/
alias bare_energy_limit_above_half_at_original_angle := XXZ.Source.Gibbs.TBA.Bridge.Steps.energy_easyPlane_large_original

end XXZ.StringHypothesis.Chapter07.TypicalEigenstatesAndBareEnergy
end
