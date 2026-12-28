import StringsIX.VertTrack

/-! The same subsequence gives (diff) and the directional identities
in the terminal strip. The value is determined by the logarithmic
derivative on the selected Gibbs law, not an independently chosen basis. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}


open MeasureTheory Selection Selection.Joint
open scoped ENNReal
namespace Frames
local notation "Root" => XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Point
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
variable (G : Frames per t a g) (d : Schedule T) (r₀ r : T)

variable {B : Sigma Index → Prop} {u : ℕ → Sigma Index} {m : ℕ → Measure Root}
    {ρ : FiniteMeasure (OnePoint ℂ)} {ν : ℝ} {s : ℕ} {J : ℕ → T → Cylinder → ℝ}

def derivative_at (t : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) (x : Cylinder) (v : ℂ) :=
  limitPotential ρ (differential id v) (2*coord x + displacement t 0)

def ReadsNode (s : ℕ) (ρ : FiniteMeasure (OnePoint ℂ)) :=
  ∀ᵐ x ∂horizontal.prod angular, x ∈ onStrip s → ∀ a : ℂ,
    Tendsto (node (G.chain d r₀) r (2*coord x)) (large (G.activeWeights d r)) (𝓝 a) →
    derivative_at t ρ x 1 = a.re ∧ derivative_at t ρ x Complex.I = -a.im

theorem reads (v : ℂ)
    (e : G.Extracted d r J ν horizontal angular B u m ρ)
    (ht : ProbIX.Passes (horizontal.prod angular) (G.nodeErrors d r₀ r s) u) :
    ∀ᵐ x ∂horizontal.prod angular, x ∈ onStrip s → ∀ a : ℂ,
      Tendsto (node (G.chain d r₀) r (2*coord x)) (large (G.activeWeights d r)) (𝓝 a) →
      derivative_at t ρ x v = (a*v).re := by
  have hd := hyperbolic_sobolev (fun n => (e.potential n).1) e.weak
  obtain ⟨σ,hσ,hf⟩ := ProbIX.sobolev_points (u:=fun (_ : Unit) _ => displacement t 0)
    (a:=fun _ => displacement t 0) hd (fun _ => v) (fun _ => tendsto_const_nhds)
  have hfinite := ae_all_iff.mpr fun n =>
    G.node_integral d r₀ r (e.empirical n) (e.potential n) v
  filter_upwards [ht,hfinite,(complex_measure horizontal_ac angular).ae hf] with x hx hQ hlim hs a ha
  have hn := (G.track_node d r₀ r e.grows hs hx ha).comp hσ.tendsto_atTop
  have hm := Complex.continuous_re.continuousAt.tendsto.comp (hn.mul_const v)
  refine tendsto_nhds_unique ((hlim ()).2) (hm.congr' ?_)
  exact Eventually.of_forall fun n => (hQ (σ n)).symm

theorem extract_with_node [TopologicalSpace T] [PreconnectedSpace T]
    (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hν : Tendsto (fun L => ((d.m r L).val:ℝ)/L) atTop (𝓝 ν))
    (hp : ∀ᵐ p ∂horizontal.prod angular, (G.chain d r₀).Results J p)
    (hj : ∀ D, Measurable (J D r))
    (hn : ∀ᵐ x ∂horizontal.prod angular, G.nearNode d r₀ r s x)
    (hb : ∃ᶠ y in large (G.activeWeights d r), B y) :
    ∃ u m ρ, G.Extracted d r J ν horizontal angular B u m ρ ∧ G.ReadsNode d r₀ r s ρ := by
  obtain ⟨u,m,ρ,e,h⟩ := G.extract_more d r₀ r (G.node_small d r₀ r hn) horizontal_ac ht hν hp hj hb
  refine ⟨u,m,ρ,e,?_⟩
  filter_upwards [G.reads d r₀ r 1 e h,G.reads d r₀ r Complex.I e h] with x hx hy hs a ha
  exact ⟨by simpa using hx hs a ha, by simpa using hy hs a ha⟩

#print axioms reads
#print axioms extract_with_node
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end
