import StringsIX.OppScheduleResults
import StringsIX.OppScheduleRoute

/-! §5.1. For arbitrary prescribed sector counts, simultaneously for
open and twisted periodic chains, construct a path of physical Gibbs
laws. No path estimates on the Bethe eigenvalues are assumed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}

open Model

open MeasureTheory MeasureTheory.Measure
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
variable {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {η : Measure (AddCircle (2*Real.pi))} [η.IsAddHaarMeasure]
  {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}

theorem two_chains (G : Frames false t a g) {φ : ℝ} (P : Frames true t φ 0)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (b : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (z : ℝ) (d : Schedule Route.Interval),
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      ∀ᵐ x ∂μ.prod η,
        let J := physicalRate t d (Route.field z)
        (G.table.openSystem d Route.first (Ends.mk t a g)).Results J x ∧
        (P.table.periodicSystem d Route.first t φ).Results J x := by
  obtain ⟨z,⟨hz,hu⟩,_⟩ := field_unique b (Real.cos t) hν hν'
  obtain ⟨d,hM,hd,h⟩ := Route.route hz hu hν hν' hm hc
  have hlast : d.coupling Route.last = b := by rw [hd]; norm_num [Route.last,Route.coupling]
  have hch (r : Route.Interval) := hc _
    (linkTemperature_pos (d.coupling r) (Route.field z r) (Real.cos t))
  exact ⟨z,d,hz,hu,hM,hlast,(G.open_results hn ht h (.inl hch)).and (P.periodic_results hn ht h (.inl hch))⟩

theorem actual (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (p s : ℕ) (hs : 0 < s) (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k p s t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k p s t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      ∀ᵐ x ∂μ.prod η,
        let J := physicalRate t d (Route.field z)
        (G.table.openSystem d Route.first (Ends.mk t a g)).Results J x ∧
        (P.table.periodicSystem d Route.first t φ).Results J x := by
  obtain ⟨G,hG⟩ := Frames.select hr hn false a g p s hs
  obtain ⟨P,hP⟩ := Frames.select hr hn true φ 0 p s hs
  obtain ⟨z,d,h⟩ := two_chains (μ:=μ) (η:=η) G P hn ht hν hν' b hm hc
  exact ⟨G,P,z,d,hG,hP,h⟩

#print axioms two_chains
#print axioms actual
end XXZ.StringsIX.Resonance.Opp.General
end
