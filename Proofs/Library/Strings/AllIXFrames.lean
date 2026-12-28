import StringsIX.AbsIXResult

/-! Choose the physical basis before quantifying over the sequences
of particle numbers. The intermediate path may depend on the sequence. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Selection.Joint.Laplace
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
local notation "Lst" => Route.last

variable {a g φ : ℝ} {G : Frames false c.t a g} {P : Frames true c.t φ 0}


def Preset (c : Model) {per : Bool} {a g : ℝ} (F : Frames per c.t a g) :=
  ∀ L (k : Fin (L+1)), Selection.Prescribed per L k c.p c.s c.t a g
        (F.V L k) (F.F L k) (F.Q L k)

theorem fixed_terminal (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (hG : Preset c G) (hP : Preset c P) :
    ∃ (z : ℝ) (d : Schedule Route.Interval),
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
      d.m Lst = m ∧ d.coupling Lst = b ∧
      uniformBulk b z (Real.cos c.t) ∧
      G.TerminalLimits d ν b z c.p c.s c.hs c.hp hs.1 c.hn ∧
      P.TerminalLimits d ν b z c.p c.s c.hs c.hp hs.1 c.hn := by
  have e : ∃ (z : ℝ) (d : Schedule Route.Interval),
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
      d.m Lst = m ∧ d.coupling Lst = b ∧ uniformBulk b z (Real.cos c.t) ∧
      ∀ᵐ x ∂General.horizontal.prod angular,
        let J := physicalRate c.t d (Route.field z)
        (G.table.openSystem d Route.first (Ends.mk c.t a g)).Results J x ∧
        (P.table.periodicSystem d Route.first c.t φ).Results J x := by
    rcases hc with h|hc
    · subst b
      obtain ⟨z,d,hz,hD,hM,hc,h⟩ := Hot.thermal_path c.t hν hν' hm
      exact ⟨z,d,hz,hD,hM,congrFun hc _,bulk_zero _ _,
        (G.open_results c.hn ht.1.le h (.inr hc)).and (P.periodic_results c.hn ht.1.le h (.inr hc))⟩
    obtain ⟨z,d,hz,hD,hM,hB,h⟩ :=
      two_chains (μ:=General.horizontal) (η:=angular) G P c.hn ht.1.le hν hν' b hm hc
    exact ⟨z,d,hz,hD,hM,hB,bulk_cited hc _ _ _,h⟩
  obtain ⟨z,d,hz,hD,hM,hB,hu,h⟩ := e
  rw [← hM] at hm
  have hR := together_of_data (μ:=General.horizontal) (η:=angular) G P hr c.hn hν hν' hm
    c.p c.s c.hs c.hp hs.1 hG hP (by rwa [hB]) (by rwa [hB]) h
  rw [hB] at hR
  refine ⟨z,d,hz,hD,hM,hB,hu,
    G.obtain_terminal d ht hm (by rw [hB,field_final]; exact hu) (hR.mono fun x hv => hv.1) ?_,
    P.obtain_terminal d ht hm (by rw [hB,field_final]; exact hu) (hR.mono fun x hv => hv.2.1) ?_⟩
  · filter_upwards [hR] with x hx w hw hy he hi
    exact (hx.2.2 w hw hy he hi).1
  filter_upwards [hR] with x hx w hw hy he hi
  exact (hx.2.2 w hw hy he hi).2

theorem fixed_joint (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (hG : Preset c G) (hP : Preset c P) :
    ∃ (z : ℝ) (d : Schedule Route.Interval),
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
      d.m Lst = m ∧ d.coupling Lst = b ∧ Joint hs G P d ν b z := by
  obtain ⟨z,d,hz,hD,hM,hB,hu,h,k⟩ := fixed_terminal hs hr ht hν hν' hc hm hG hP
  exact ⟨z,d,hz,hD,hM,hB,joint hB hD hu (strong_limits hs hB hu h) (strong_limits hs hB hu k)⟩

#print axioms fixed_terminal
#print axioms fixed_joint
end XXZ.StringsIX.Resonance.Opp.Absolute
end
