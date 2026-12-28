import StringsIX.VertDistance
import StringsIX.VertNode

/-! Selection on the strip about the negative real axis in the
exponential coordinate. No continuity of the final observable is
needed to obtain a subsequence. -/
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

variable {s : ℕ}

def onStrip (s : ℕ) : Set Cylinder :=
  {x | x.1 ≠ 0 ∧ ∃ y : ℝ, |y-Real.pi| < Real.pi/(s:ℝ) ∧
      (y : AddCircle (2*Real.pi)) = x.2}

theorem onStrip_measurable (s : ℕ) : MeasurableSet (onStrip s) := by
  have h : IsOpenMap ((↑) : ℝ → AddCircle (2*Real.pi)) :=
    QuotientAddGroup.isOpenMap_coe
  have hp := h {y : ℝ | |y-Real.pi| < Real.pi/(s:ℝ)}
    (isOpen_lt (by fun_prop) continuous_const)
  exact ((isOpen_ne_fun continuous_fst continuous_const).inter
    (hp.preimage (continuous_snd (X:=ℝ)))).measurableSet

def probe (s : ℕ) (y : Sigma Index) (x : Cylinder) : ℂ :=
  if x ∈ onStrip s then node (G.chain d r₀) r (2*coord x) y else 0

theorem probe_measurable (s : ℕ) (y : Sigma Index) :
    Measurable (G.probe d r₀ r s y) :=
  Measurable.ite (onStrip_measurable s) (G.node_measurable d r₀ r y) measurable_const

def nodeErrors (s : ℕ) (k : ℕ) (y : Sigma Index) : Set Cylinder :=
  {x | ProbIX.outside (G.activeWeights d r) (G.probe d r₀ r s) (1/((k:ℝ)+1)) y x}

def nearNode (s : ℕ) (x : Cylinder) :=
  ∀ w : ℂ, w.re ≠ 0 → |w.im-Real.pi| < Real.pi/(s:ℝ) →
    w.re = x.1 → (w.im : AddCircle (2*Real.pi)) = x.2 →
      ∃ a, Tendsto (node (G.chain d r₀) r (2*coord x)) (large (G.activeWeights d r)) (𝓝 a)

theorem node_small (h : ∀ᵐ x ∂horizontal.prod angular, G.nearNode d r₀ r s x) :
    ProbIX.Small (large (G.activeWeights d r)) (horizontal.prod angular)
      (G.nodeErrors d r₀ r s) := by
  intro k
  refine ProbIX.outside_small _ _ (G.probe_measurable d r₀ r s) ?_ (by positivity)
  filter_upwards [h] with x hx
  by_cases ht : x ∈ onStrip s
  · rcases (show x.1 ≠ 0 ∧ ∃ y : ℝ, |y-Real.pi| < Real.pi/(s:ℝ) ∧
        (y : AddCircle (2*Real.pi)) = x.2 from ht) with ⟨hh,y,hy,he⟩
    simpa only [probe,ite_eq_left ht] using hx ⟨x.1,y⟩ hh hy rfl he
  simp only [probe,ite_eq_right ht]
  exact ⟨0,tendsto_const_nhds⟩

theorem track_node {u : ℕ → Sigma Index} (hu : StrictMono (Sigma.fst ∘ u))
    {x : Cylinder} (hx : x ∈ onStrip s)
    (hp : ∀ k, ∀ᶠ n in atTop, x ∉ G.nodeErrors d r₀ r s k (u n))
    {a : ℂ} (ha : Tendsto (node (G.chain d r₀) r (2*coord x))
      (large (G.activeWeights d r)) (𝓝 a)) :
    Tendsto (fun n => node (G.chain d r₀) r (2*coord x) (u n)) atTop (𝓝 a) := by
  have hc : Tendsto (fun y => G.probe d r₀ r s y x) (large (G.activeWeights d r))
      (𝓝 a) := by simpa only [probe,ite_eq_left hx] using ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hh := ProbIX.outside_bound (G.activeWeights d r) (G.probe d r₀ r s)
    (δ:=1/((k:ℝ)+1)) (by positivity) hc
  filter_upwards [hp k,hu.tendsto_atTop.eventually hh] with n hn he
  have hdist := (he (u n).2).2 hn
  simp only [Function.comp_apply, Sigma.eta, probe,ite_eq_left hx] at hdist
  exact hdist.trans (by linarith)

#print axioms onStrip_measurable
#print axioms node_small
#print axioms track_node
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end
