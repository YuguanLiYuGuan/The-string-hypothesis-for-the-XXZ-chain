import StringsIX.VertXi

/-! Lemma 5.1 for the actual tilted Gibbs law. The same deterministic
function works for the open and twisted periodic chains. -/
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

open Route
variable {ρ : ℝ} {m : (L : ℕ) → Fin (L+1)}

theorem comparisons_both (G : Frames false t a g) {φ : ℝ} (P : Frames true t φ 0)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (b : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ρ))
    (hb : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ d : Schedule Interval, d.m last = m ∧ d.coupling last = b ∧
      G.Comparisons d first ∧ P.Comparisons d first := by
  rcases hb with rfl|hc
  · obtain ⟨z,d,_,_,hM,hc,h⟩ := Hot.thermal_path t hρ hρ' hm
    exact ⟨d,hM,congrFun hc _,G.comparisons hn ht h (.inr hc),
      P.comparisons hn ht h (.inr hc)⟩
  obtain ⟨z,⟨hz,hu⟩,_⟩ := field_unique b (Real.cos t) hρ hρ'
  obtain ⟨d,hM,hd,h⟩ := Route.route hz hu hρ hρ' hm hc
  have hlast : d.coupling last = b := by rw [hd]; norm_num [last,coupling]
  have hch (r : Interval) := hc _
    (linkTemperature_pos (d.coupling r) (Route.field z r) (Real.cos t))
  exact ⟨d,hM,hlast,G.comparisons hn ht h (.inl hch),P.comparisons hn ht h (.inl hch)⟩

theorem actual_xi (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ρ))
    (hb : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0) (d : Schedule Interval),
      d.m last = m ∧ d.coupling last = b ∧
      G.Comparisons d first ∧ P.Comparisons d first := by
  obtain ⟨G⟩ := fixed_frames false t a g
  obtain ⟨P⟩ := fixed_frames true t φ 0
  exact ⟨G,P,comparisons_both G P hn ht hρ hρ' b hm hb⟩

#print axioms comparisons_both
#print axioms actual_xi
end XXZ.StringsIX.Resonance.Opp.General
end
