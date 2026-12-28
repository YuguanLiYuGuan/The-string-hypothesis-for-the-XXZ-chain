import StringsIX.VertSelect
import StringsIX.OppScheduleMeasured
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Analysis.Fourier.AddCircle

/-! The easy-plane limiting identity (diff), with no input from TBA
and without a tightness assumption off the compactification. -/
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
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}

def horizontal : Measure ℝ := (volume : Measure ℝ).toFinite
def angular : Measure (AddCircle (2*Real.pi)) := AddCircle.haarAddCircle

instance : IsProbabilityMeasure horizontal := by unfold horizontal; infer_instance
instance : IsProbabilityMeasure angular := by unfold angular; infer_instance
instance : angular.IsAddHaarMeasure := by unfold angular; infer_instance

theorem horizontal_ac : horizontal ≪ volume := fun _ h => toFinite_apply_eq_zero_iff.mpr h

instance : NullSingletonClass horizontal where
  measure_singleton x := horizontal_ac (measure_singleton x)

theorem same_area :
    (volume : Measure Segment.Plane.Point) ≪ horizontal.prod angular :=
  (absolutelyContinuous_toFinite (volume : Measure ℝ)).prod
    (absolutelyContinuous_isAddHaarMeasure _ angular)

namespace Frames
def Limits (G : Frames per t a g) (d : Schedule Route.Interval) (ν z : ℝ) : Prop :=
  ∀ B : Sigma Index → Prop, (∃ᶠ y in large (G.activeWeights d Route.last), B y) →
    ∃ u m ρ, G.Extracted d Route.last (physicalRate t d (Route.field z)) ν
      horizontal angular B u m ρ

theorem limits (G : Frames per t a g) {d : Schedule Route.Interval} {z : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hm : Tendsto (fun L => ((d.m Route.last L).val:ℝ)/L) atTop (𝓝 ν))
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B)
    (hp : ∀ᵐ p ∂horizontal.prod angular,
      (G.chain d Route.first).Results (physicalRate t d (Route.field z)) p) :
    G.Limits d ν z := fun _ h =>
  G.extract_limit d Route.first Route.last horizontal_ac ht hm hp
    (fun D => physicalRate_measurable _ _ D _ (hc _ (linkTemperature_pos _ _ _))) h
end Frames

theorem actual_limits (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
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
      G.Limits d ν z ∧ P.Limits d ν z := by
  obtain ⟨G,P,z,d,hG,hP,hz,hu,hM,hb,h⟩ := actual (μ:=horizontal) (η:=angular)
    hr hn ht.1.le hν hν' b a g φ hm p s hs hc
  rw [← hM] at hm
  exact ⟨G,P,z,d,hG,hP,hz,hu,hM,hb,G.limits ht hm hc (h.mono fun _ he => he.1),
    P.limits ht hm hc (h.mono fun _ he => he.2)⟩

#print axioms same_area
#print axioms actual_limits
end XXZ.StringsIX.Resonance.Opp.General
end
