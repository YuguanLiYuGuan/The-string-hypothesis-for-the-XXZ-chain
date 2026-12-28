import XXZProofs.Chapter05
import Batteries.Tactic.Alias

/-!
# Lemma 5.3. Propagation of discrepancies between successive lengths

For Δ ≥ 1 and a weak limit selected under the sector Gibbs law, put Eₙ(y) = 𝓘ₙ₊₁(x,y) − V(x +
i(nt + y)) + V(x + i(nt − y)). At almost every (x,y) with 0 < y < t, the following implication
holds for every n ≥ 2. If Eₙ₋₁(t − y) ≠ 0 then Eₙ(y) ≤ −Gₙ(y), with equality when Eₙ₋₁(t − y)
< 0.

Paper: thermal/10_axisroots.tex:25-31 (lem:propagate).
-/

noncomputable section
namespace XXZ.StringHypothesis.Chapter05.Propagation

/-- At Δ = 1, given the isotropic solution and its normal derivatives, use t = 1 and the
reflection y ↦ 1 − y. The recurrence holds for the extracted weak limits with 0 < ν < 1 and
∂_z p = ν − 1/2. -/
alias isotropic_discrepancy_recurrence := XXZ.Source.Gibbs.TBA.Bridge.Steps.propagate_isotropic

/-- For Δ > 1 the real part x lies on the rapidity circle and t = arcosh Δ. Under the matching
field condition the recurrence holds almost everywhere in the product of that circle with
(0,t), for 0 < ν < 1. -/
alias easy_axis_discrepancy_recurrence := XXZ.Source.Gibbs.TBA.Bridge.Steps.propagate_easyAxis

end XXZ.StringHypothesis.Chapter05.Propagation
end
