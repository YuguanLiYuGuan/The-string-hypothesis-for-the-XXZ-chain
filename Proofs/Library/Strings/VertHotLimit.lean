import StringsIX.VertHot

/-! In the absence of interactions the field alone suffices to go
from the origin to the desired density. Both open and periodic
potential differences follow for arbitrary fixed Bethe frames. -/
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
open MeasureTheory AnnalsGibbs.Gibbs
open Segment.Plane.Origin
namespace Hot
open Route
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}

theorem all_frames (G : Frames false t a g) {φ : ℝ} (P : Frames true t φ 0)
    (hn : Complex.sinh (Complex.I*t) ≠ 0)
    (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν)) :
    ∃ (z : ℝ) (d : Schedule Interval), z ≤ 0 ∧
      HasDerivAt (pressure 0 (Real.cos t)) (ν-1/2) z ∧
      d.m last = m ∧ d.coupling = (fun _ => 0) ∧
      G.Limits d ν z ∧ P.Limits d ν z := by
  obtain ⟨z,d,hz,hu,hM,hc,h⟩ := thermal_path t hν hν' hm
  rw [← hM] at hm
  have hm' (D : ℕ) := physicalRate_of_bulk d (field z) D last (h.bulk last)
  refine ⟨z,d,hz,hu,hM,hc,?_,?_⟩
  · exact fun _ he => G.extract_limit d first last horizontal_ac ht hm
      (G.open_results hn ht.1.le h (.inr hc)) hm' he
  exact fun _ he => P.extract_limit d first last horizontal_ac ht hm
    (P.periodic_results hn ht.1.le h (.inr hc)) hm' he

theorem both (hn : Complex.sinh (Complex.I*t) ≠ 0)
    (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν)) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0)
      (z : ℝ) (d : Schedule Interval), z ≤ 0 ∧
      HasDerivAt (pressure 0 (Real.cos t)) (ν-1/2) z ∧
      d.m last = m ∧ d.coupling = (fun _ => 0) ∧
      G.Limits d ν z ∧ P.Limits d ν z := by
  obtain ⟨G⟩ := fixed_frames false t a g
  obtain ⟨P⟩ := fixed_frames true t φ 0
  exact ⟨G,P,all_frames G P hn ht hν hν' hm⟩

#print axioms all_frames
#print axioms both
end Hot
end XXZ.StringsIX.Resonance.Opp.General
end
