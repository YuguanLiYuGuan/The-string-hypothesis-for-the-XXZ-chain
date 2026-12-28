import StringsIX.AbsIXUnique
import StringsIX.JoinSobolev
import StringsIX.ProbIXProduct

/-! Local convergence in probability for empirical potentials and their
weak directional derivatives on every disk, including translations
that vary with the length. The final two statements apply to Q itself. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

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
open scoped ENNReal
variable {per : Bool} {a g ν : ℝ} {G : Frames per c.t a g}
  {d : Schedule Route.Interval} {B : Sigma Index → Prop} {u : ℕ → Sigma Index}
  {m : ℕ → Measure Root}
local notation "Lst" => Route.last
variable {κ : FiniteMeasure (OnePoint ℂ)} {l : ℕ → ℂ} {y : ℂ}
  {K : ℂ → Root → ℝ} {q : ℝ≥0∞}

def errorOn (K : ℂ → Root → ℝ) (q : ℝ≥0∞) (R : ℝ) (ρ κ : FiniteMeasure (OnePoint ℂ))
    (x y : ℂ) :=
  eLpNorm ((fun w => limitPotential ρ K (w+x)) -
    (fun w => limitPotential κ K (w+y))) q (Selection.window R)

theorem sample_lp (e : Sample G d ν z B u m ρ)
    [Fact (1 ≤ q)] (hk : ContinuousKernel q K) (hj : JointlyMeasurable K) (R : ℝ)
    (hl : Tendsto l atTop (𝓝 y)) :
    Tendsto (fun n => errorOn K q R (roots G (u n)) ρ (l (u n).1) y) atTop (𝓝 0) := by
  have hu := hl.comp (Frames.Extracted.grows e).tendsto_atTop
  have hm n := (Frames.Extracted.potential e n).1
  have he (n : ℕ) : onSphere (m n) (hm n) = roots G (u n) :=
    Represents.unique (G:=G) (y:=u n)
      ⟨m n,Frames.Extracted.empirical e n,Frames.Extracted.potential e n,rfl⟩
      (represents_roots (Frames.Extracted.length e n))
  refine (hk.limit hj hm (Frames.Extracted.weak e) hu R).congr' (Eventually.of_forall ?_)
  intro n
  dsimp only [Function.comp_apply]
  rw [← he n]
  apply eLpNorm_congr_ae
  exact EventuallyEq.sub (Eventually.of_forall fun w => (sphere_integral (hm n) (K (w+l (u n).1))).symm)
    EventuallyEq.rfl

theorem probability_lp {hs : c.strip} (h : Strong hs G d ν b z) (hr : Candidate hs d ν b z ρ)
    [Fact (1 ≤ q)] (hk : ContinuousKernel q K) (hj : JointlyMeasurable K)
    (R : ℝ) (hl : Tendsto l atTop (𝓝 y)) :
    Tendsto (fun x => errorOn K q R (roots G x) ρ (l x.1) y)
      (large (G.activeWeights d Lst)) (𝓝 0) := by
  apply tendsto_def.mpr
  intro U hU
  change ∀ᶠ x in large (G.activeWeights d Lst), errorOn K q R (roots G x) ρ (l x.1) y ∈ U
  by_contra hn
  obtain ⟨u,m,κ,e,ht,_⟩ := h _ (not_eventually.mp hn)
  have he := (candidate e ht).unique hr
  subst κ
  obtain ⟨n,hm⟩ := ((sample_lp e hk hj R hl).eventually_mem hU).exists
  exact Frames.Extracted.event e n hm

theorem sobolev_probability {hs : c.strip} (h : Strong hs G d ν b z)
    (hr : Candidate hs d ν b z ρ) (hq : 1 ≤ q) (hq' : q < 2)
    (R : ℝ) (hl : Tendsto l atTop (𝓝 y)) (v : ℂ) :
    Tendsto (fun x => errorOn (projectedKernel id) q R (roots G x) ρ (l x.1) y)
      (large (G.activeWeights d Lst)) (𝓝 0) ∧
    Tendsto (fun x => errorOn (differential id v) q R (roots G x) ρ (l x.1) y)
      (large (G.activeWeights d Lst)) (𝓝 0) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  exact ⟨probability_lp h hr (hyperbolic_lp hq') hyperbolic_measurable R hl,
    probability_lp h hr (hyperbolic_differential hq' v)
      (differential_measurable continuous_id v) R hl⟩

def qLog (G : Frames per t a g) (i : Sigma Index) :=
  normalizedLog i.1 (passes per) (G.qSample i)

def qDirectional (G : Frames per t a g) (v : ℂ) (i : Sigma Index) (w : ℂ) :=
  (deriv (G.qSample i) w / G.qSample i w / ((passes per:ℂ)*i.1) * v).re

theorem empirical_log (G : Frames per t a g) (i : Sigma Index) :
    ∃ C : ℝ, 0 < i.1 → ∀ (x v : ℂ), ∀ᵐ w : ℂ ∂volume,
      V (roots G i) (w+x) = qLog G i (w+x) + C ∧
      limitPotential (roots G i) (differential id v) (w+x) = qDirectional G v i (w+x) := by
  by_cases hi : 0 < i.1
  · obtain ⟨μ,he,hp,hh⟩ := represents_roots (G:=G) hi
    obtain ⟨C,hC⟩ := hp.2.2
    refine ⟨C,fun _ x v => ?_⟩
    have hn : G.qSample i ≠ 0 := (G.fixed i.1 i.2.1 i.2.2).2.1
    filter_upwards [ae_shift_of_entire volume (G.q_analytic i) hn x,he.direction x v]
      with w hw hv
    rw [← hh]
    exact ⟨(sphere_integral hp.1 _).trans (hC _ hw),
      (sphere_integral hp.1 _).trans (hp.logarithmic hw (G.q_analytic i _).differentiableAt hv)⟩
  exact ⟨0,fun h => (hi h).elim⟩

theorem q_probability {hs : c.strip} (h : Strong hs G d ν b z)
    (hr : Candidate hs d ν b z ρ) :
    ∃ C : Sigma Index → ℝ, ∀ (q : ℝ≥0∞), 1 ≤ q → q < 2 → ∀ (R : ℝ)
      (l : ℕ → ℂ) (y : ℂ), Tendsto l atTop (𝓝 y) → ∀ v : ℂ,
      Tendsto (fun i => eLpNorm ((fun w => qLog G i (w+l i.1) + C i) -
        (fun w => V ρ (w+y))) q (Selection.window R)) (large (G.activeWeights d Lst)) (𝓝 0) ∧
      Tendsto (fun i => eLpNorm ((fun w => qDirectional G v i (w+l i.1)) -
        (fun w => limitPotential ρ (differential id v) (w+y))) q (Selection.window R))
        (large (G.activeWeights d Lst)) (𝓝 0) := by
  choose C hC using empirical_log G
  refine ⟨C,?_⟩
  intro q hq hq' R l y hl v
  obtain ⟨hp,hd⟩ := sobolev_probability h hr hq hq' R hl v
  have hh := (Prob.length (G.activeWeights d Lst)).eventually (eventually_gt_atTop 0)
  constructor
  · apply hp.congr'
    filter_upwards [hh] with i hi
    apply eLpNorm_congr_ae
    refine EventuallyEq.sub ?_ EventuallyEq.rfl
    exact (hC i hi (l i.1) v).mono (fun _ hw => hw.1) |>.filter_mono ae_restrict_le
  apply hd.congr'
  filter_upwards [hh] with i hi
  apply eLpNorm_congr_ae
  refine EventuallyEq.sub ?_ EventuallyEq.rfl
  exact (hC i hi (l i.1) v).mono (fun _ hw => hw.2) |>.filter_mono ae_restrict_le


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.sample_lp
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.probability_lp
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.sobolev_probability
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.empirical_log
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.q_probability
end XXZ.StringsIX.Resonance.Opp.Absolute
end

/-! The probabilities below are finite sums over the actual selected sector.
There is no sampling of another sector and no conditioning on a neighborhood
of the spectral parameter. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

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

open scoped ENNReal
variable {per : Bool} {a g φ ν : ℝ} {G : Frames per t a g} {d : Schedule Route.Interval}
local notation "Lst" => Route.last

def success {X : Type} (G : Frames per t a g) (d : Schedule Route.Interval)
    (Z : Sigma Index → X) (U : Set X) (L : ℕ) :=
  ∑ i : Sector L (d.m Lst L), if Z (Frames.inject d Lst ⟨L,i⟩) ∈ U then
    (G.chosen d Lst).p L i else 0

theorem success_tends {X : Type} [TopologicalSpace X] {Z : Sigma Index → X} {x : X}
    (h : Tendsto Z (large (G.activeWeights d Lst)) (𝓝 x)) {U : Set X} (hu : U ∈ 𝓝 x) :
    Tendsto (success G d Z U) atTop (𝓝 1) := by
  rw [G.large_eq,tendsto_map'_iff] at h
  exact ProbIX.success_probability (G.chosen d Lst) h hu

variable {hs : c.strip} {A : Frames false c.t a g} {P : Frames true c.t φ 0}

theorem Joint.probability (h : Joint hs A P d ν b z) {U : Set (FiniteMeasure (OnePoint ℂ))}
    (hU : U ∈ 𝓝 (sourceLimit hs ν b)) :
    Tendsto (success A d (roots A) U) atTop (𝓝 1) ∧
    Tendsto (success P d (roots P) U) atTop (𝓝 1) :=
  ⟨success_tends h.open_limit hU,success_tends h.twisted_limit hU⟩

theorem Joint.probes (h : Joint hs A P d ν b z) {X : Type} [TopologicalSpace X]
    (f : FiniteMeasure (OnePoint ℂ) → X) (hf : ContinuousAt f (sourceLimit hs ν b))
    {U : Set X} (hU : U ∈ 𝓝 (f (sourceLimit hs ν b))) :
    Tendsto (success A d (f ∘ roots A) U) atTop (𝓝 1) ∧
    Tendsto (success P d (f ∘ roots P) U) atTop (𝓝 1) :=
  ⟨success_tends (hf.tendsto.comp h.open_limit) hU,
   success_tends (hf.tendsto.comp h.twisted_limit) hU⟩

def Errors (G : Frames per t a g) (ρ : FiniteMeasure (OnePoint ℂ)) (d : Schedule Route.Interval)
    (q : ℝ≥0∞) (R : ℝ) (l : ℕ → ℂ) (y v : ℂ) (ε : ℝ≥0∞) :=
  let A i := errorOn (projectedKernel id) q R (roots G i) ρ (l i.1) y
  let B i := errorOn (differential id v) q R (roots G i) ρ (l i.1) y
  Tendsto (success G d (fun i => (A i,B i)) (Iio ε ×ˢ Iio ε)) atTop (𝓝 1)

theorem derivative_success {G : Frames per c.t a g} (h : Strong hs G d ν b z)
    (hr : Candidate hs d ν b z ρ) {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q < 2)
    (R : ℝ) {l : ℕ → ℂ} {y : ℂ} (hl : Tendsto l atTop (𝓝 y)) (v : ℂ)
    {ε : ℝ≥0∞} (hε : 0 < ε) : Errors G ρ d q R l y v ε := by
  obtain ⟨hp,hd⟩ := sobolev_probability h hr hq hq' R hl v
  exact success_tends (hp.prodMk_nhds hd)
    ((isOpen_Iio.prod isOpen_Iio).mem_nhds ⟨hε,hε⟩)

theorem Joint.derivative_probability (h : Joint hs A P d ν b z)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q < 2) (R : ℝ) {l : ℕ → ℂ} {y : ℂ}
    (hl : Tendsto l atTop (𝓝 y)) (v : ℂ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Errors A (sourceLimit hs ν b) d q R l y v ε ∧
    Errors P (sourceLimit hs ν b) d q R l y v ε :=
  ⟨derivative_success h.open_strong h.source hq hq' R hl v hε,
    derivative_success h.twisted_strong h.source hq hq' R hl v hε⟩


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.success_tends
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.Joint.probability
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.Joint.probes
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.derivative_success
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.Joint.derivative_probability
end XXZ.StringsIX.Resonance.Opp.Absolute
end
