import StringsIX.VertTerminal
import StringsIX.VertHotLimit

/-! Full terminal extraction at zero coupling with no estimate on an
interacting Gibbs state. The only external input in the prescribed
basis version is the analytic diagonalization of a normal curve. -/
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

open MeasureTheory Selection
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Fst" => Route.first
local notation "Lst" => Route.last
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)} {p s : ℕ} {b z : ℝ}
namespace Hot
theorem terminal (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi) (hps : p.Coprime s) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k p s t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k p s t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      z ≤ 0 ∧ HasDerivAt (pressure 0 (Real.cos t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = 0 ∧
      G.TerminalLimits d ν 0 z p s hs hp hps hn ∧
      P.TerminalLimits d ν 0 z p s hs hp hps hn := by
  obtain ⟨G,hG⟩ := Frames.select hr hn false a g p s hs
  obtain ⟨P,hP⟩ := Frames.select hr hn true φ 0 p s hs
  obtain ⟨z,d,hz,hD,hM,hc,h⟩ := thermal_path t hν hν' hm
  rw [← hM] at hm
  have hB : d.coupling Lst = 0 := congrFun hc _
  have hu : uniformBulk (d.coupling Lst) z (Real.cos t) := by rw [hB]; exact bulk_zero _ _
  have hR := together_of_data (μ:=horizontal) (η:=angular) G P hr hn hν hν' hm
    p s hs hp hps hG hP (by rwa [hB]) hu
    ((G.open_results hn ht.1.le h (.inr hc)).and (P.periodic_results hn ht.1.le h (.inr hc)))
  rw [hB] at hR
  refine ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,
    G.obtain_terminal d ht hm (h.bulk Lst) (hR.mono fun x hv => hv.1) ?_,
    P.obtain_terminal d ht hm (h.bulk Lst) (hR.mono fun x hv => hv.2.1) ?_⟩
  · filter_upwards [hR] with x hx w hw hy he hi
    exact (hx.2.2 w hw hy he hi).1
  filter_upwards [hR] with x hx w hw hy he hi
  exact (hx.2.2 w hw hy he hi).2

#print axioms terminal
end Hot
end XXZ.StringsIX.Resonance.Opp.General
end
