import StringsIX.VertIdentify
import StringsIX.NodeIXTogether

/-! For both actual Gibbs laws every non-negligible event admits
a sequence whose measures obey the full set of strict differences
and the two terminal directional equations, simultaneously. -/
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
namespace Frames
variable (G : Frames per t a g) (d : Schedule Route.Interval)

def TerminalInput (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi) (hps : p.Coprime s)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (b z : ℝ) (x : Cylinder) :=
  ∀ (w : ℂ) (hw : w.re ≠ 0) (hy : |w.im-Real.pi| < Real.pi/(s:ℝ)),
    w.re = x.1 → (w.im : AddCircle (2*Real.pi)) = x.2 →
    let c := observation p s t hs hp hn w hw
    Tendsto (node (G.chain d Fst) Lst (2*coord x))
      (large ((G.chain d Fst).w Lst)) (𝓝 (target b z c ⟨hps,hy⟩))

def Terminal (t : ℝ) (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi)
    (hps : p.Coprime s) (hn : Complex.sinh (Complex.I*t) ≠ 0) (b z : ℝ)
    (ρ : FiniteMeasure (OnePoint ℂ)) : Prop :=
  ∀ᵐ x : Cylinder ∂volume, ∀ (w : ℂ) (hw : w.re ≠ 0)
    (hy : |w.im-Real.pi| < Real.pi/(s:ℝ)), w.re = x.1 →
    (w.im : AddCircle (2*Real.pi)) = x.2 →
    let c := observation p s t hs hp hn w hw
    let a := target b z c ⟨hps,hy⟩
    derivative_at t ρ x 1 = a.re ∧ derivative_at t ρ x Complex.I = -a.im

def TerminalLimits (ν b z : ℝ) (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi)
    (hps : p.Coprime s) (hn : Complex.sinh (Complex.I*t) ≠ 0) :=
  ∀ B : Sigma Index → Prop, (∃ᶠ y in large (G.activeWeights d Lst), B y) →
    ∃ u m ρ, G.Extracted d Lst (physicalRate t d (Route.field z)) ν
      horizontal angular B u m ρ ∧ Terminal t p s hs hp hps hn b z ρ

theorem obtain_terminal {hs : 0 < s} {hp : (s:ℝ)*t = p*Real.pi}
    {hps : p.Coprime s} {hn : Complex.sinh (Complex.I*t) ≠ 0}
    (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hν : Tendsto (fun L => ((d.m Lst L).val:ℝ)/L) atTop (𝓝 ν))
    (hc : uniformBulk (d.coupling Lst) (Route.field z Lst) (Real.cos t))
    (hR : ∀ᵐ x ∂horizontal.prod angular,
      (G.chain d Fst).Results (physicalRate t d (Route.field z)) x)
    (hT : ∀ᵐ x ∂horizontal.prod angular, G.TerminalInput d p s hs hp hps hn b z x) :
    G.TerminalLimits d ν b z p s hs hp hps hn := by
  intro B hB
  have hN : ∀ᵐ x ∂horizontal.prod angular, G.nearNode d Fst Lst s x := by
    filter_upwards [hT] with x hx w hw hy he hi
    rw [← G.chain_w d Fst Lst]
    exact ⟨_,hx w hw hy he hi⟩
  obtain ⟨u,m,ρ,e,h⟩ := G.extract_with_node d Fst Lst ht hν hR
    (fun D => physicalRate_of_bulk _ _ D _ hc) hN hB
  refine ⟨u,m,ρ,e,same_area.ae_le ?_⟩
  filter_upwards [h,hT] with x h₁ h₂ w hw hy he hi
  apply h₁ ⟨he ▸ hw,w.im,hy,hi⟩
  rw [← G.chain_w d Fst Lst]
  exact h₂ w hw hy he hi

end Frames

theorem actual_terminal (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi) (hps : p.Coprime s)
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k p s t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k p s t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      G.TerminalLimits d ν b z p s hs hp hps hn ∧
      P.TerminalLimits d ν b z p s hs hp hps hn := by
  obtain ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,hR⟩ :=
    actual_together (μ:=horizontal) (η:=angular) hr hn ht.1.le hν hν' b a g φ hm p s hs hp hps hc
  rw [← hM] at hm
  refine ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,
    G.obtain_terminal d ht hm (bulk_cited hc _ _ _) (hR.mono fun x hv => hv.1) ?_,
    P.obtain_terminal d ht hm (bulk_cited hc _ _ _) (hR.mono fun x hv => hv.2.1) ?_⟩
  · filter_upwards [hR] with x hx w hw hy he hi
    exact (hx.2.2 w hw hy he hi).1
  filter_upwards [hR] with x hx w hw hy he hi
  exact (hx.2.2 w hw hy he hi).2

#print axioms Frames.obtain_terminal
#print axioms actual_terminal
end XXZ.StringsIX.Resonance.Opp.General
end
