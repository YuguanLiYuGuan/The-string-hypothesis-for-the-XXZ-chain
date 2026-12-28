import StringsIX.VertPoint
import StringsIX.VertHotTerminal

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

open Segment.Plane.Origin MeasureTheory MeasureTheory.Measure
variable [TopologicalSpace T] {d : Schedule T} {z ν : T → ℝ} {r₀ : T}
variable {p : Point} {M : ℕ}
namespace Frames

variable [PreconnectedSpace T]

/-- The excluded sets are a zero real coordinate, a Baxter
zero in a shifted denominator, or a tie other than a periodic one. -/
def Comparisons (G : Frames per t a g) (d : Schedule T) (r₀ : T) :=
  let f := G.chain d r₀
  ∀ x : Point, x.1 ≠ 0 → f.Regular x →
    (∃ s : ℤ, ∀ i j : ℤ, H t x i = H t x j ↔ s ∣ i-j) → f.Xi x

theorem comparisons (G : Frames per t a g)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (h : Thermal d r₀ t z ν)
    (hc : (∀ r, BergamaschiChen (linkTemperature (d.coupling r) (z r) (Real.cos t))) ∨
      d.coupling = fun _ => 0) :
    G.Comparisons d r₀ := by
  rintro x hx hq ⟨s,hs⟩
  cases per
  · exact Family.xi_point (G.table.open_represents d r₀ G.opens)
      (G.table.open_right d r₀ G.opens) (G.table.open_strips d r₀ G.opens ht)
      hx hq hs (fun _ hu _ hv => G.open_integral hn ht h hc hu hv)
  exact Family.xi_point (G.table.periodic_represents d r₀ G.twisted)
    (G.table.periodic_right d r₀ G.twisted) (G.table.periodic_strips d r₀ G.twisted)
    hx hq hs (fun _ hu _ hv => G.periodic_integral hn ht h hc hu hv)

#print axioms comparisons
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end
