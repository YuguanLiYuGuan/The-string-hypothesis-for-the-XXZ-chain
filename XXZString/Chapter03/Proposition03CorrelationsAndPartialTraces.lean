import XXZProofs.Chapter03
import Batteries.Tactic.Alias

/-!
# Proposition 3.3. Decay of correlations and partial traces

In the free Gibbs state the covariance of observables on disjoint intervals decays
exponentially in the number m of intervening sites, uniformly in both support lengths. For
each fixed d, replace the state on a length-d interval by the maximally mixed state while
retaining the partial trace on its complement. Averaging over all L−d+1 placements changes the
density matrix by at most C_d/√(L−d+1) in trace norm.

Paper: thermal/03_gibbs.tex:354-371 (prop:cluster).
Equation labels: eq:covariance, eq:refresh.
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter03.CorrelationsAndPartialTraces

/-- For bounded b,z,Δ the covariance bound holds in both multiplication orders, including adjacent
intervals with m = 0. Neither observable needs to conserve particle number. -/
alias exponential_decay_of_covariance := XXZ.Source.Gibbs.TBA.Bridge.Steps.covariance_uniform

/-- Assuming exponential decay for separated supports, the free expectation of the product of the
adjoint of one centred operator and another decays exponentially in the distance between their
starting sites. -/
alias covariance_of_centred_operators := XXZ.Source.Gibbs.TBA.Bridge.Steps.Refresh.third_covariance

/-- For each fixed d and every continuous family of parameters on a compact space, the trace norm
estimate holds for all L ≥ d and both orientations of the chain. -/
alias averaged_partial_trace_bound := XXZ.Source.Gibbs.TBA.Bridge.Steps.Refresh.refresh_third

end XXZ.StringHypothesis.Chapter03.CorrelationsAndPartialTraces
end
