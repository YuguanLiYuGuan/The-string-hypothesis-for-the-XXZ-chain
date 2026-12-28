import StringsIX.AbsIXActual
import StringsIX.AbsIXCompare
import StringsIX.LapCylinder
import StringsIX.AbsIXNoSource
import StringsIX.AbsIXMid
import StringsIX.ThermoConclusion

/-! Uniqueness for rational angles uses only the mass, all strict-segment
differences and the two terminal derivatives. It does not need the odd
identity or a density formula. Apply the event extraction to obtain
convergence in probability of the actual finite empirical measures. -/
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
variable {per : Bool} {a g ν : ℝ} {G : Frames per c.t a g}
  {d : Schedule Route.Interval} {B : Sigma Index → Prop} {u : ℕ → Sigma Index}
  {m : ℕ → Measure Root}
local notation "Lst" => Route.last
variable {κ : FiniteMeasure (OnePoint ℂ)}

structure Candidate (hs : c.strip) (d : Schedule Route.Interval) (ν b z : ℝ)
    (ρ : FiniteMeasure (OnePoint ℂ)) : Prop where
  total : mass ρ = ν
  node : Node hs b z ρ
  tests : ∀ᵐ x ∂General.horizontal.prod General.angular, ∀ D,
    Segment.Plane.test c.t D x →
      Family.gapAt ρ (Frames.displacement c.t) D x =
        Segment.Plane.normalized (physicalRate c.t d (Route.field z)) D Lst x

theorem candidate {hs : c.strip} (e : Sample G d ν z B u m ρ) (h : Node hs b z ρ) :
    Candidate hs d ν b z ρ :=
  ⟨Frames.Extracted.mass e,h,Frames.Extracted.gap e⟩

theorem Candidate.unique {hs : c.strip} (h : Candidate hs d ν b z ρ)
    (k : Candidate hs d ν b z κ) : ρ = κ := by
  have he : ∀ᵐ x ∂General.horizontal.prod General.angular, sameTests c.t ρ κ x := by
    filter_upwards [h.tests,k.tests] with x hx hy D hD
    exact (hx D hD).trans (hy D hD).symm
  obtain ⟨C,hC⟩ := common_period h.node k.node he
  exact hyperbolic_formula.unique (h.total.trans k.total.symm) (global_constant hs hC)

/-- The definition retains roots at the two ends of the compactification. -/
def Represents (G : Frames per t a g) (y : Sigma Index) (ρ : FiniteMeasure (OnePoint ℂ)) :=
  ∃ μ : Measure Root, Empirical per y.1 y.2.1 μ ∧
    ∃ h : PotentialIdentity y.1 y.2.1 (passes per) (G.qSample y) (projectedKernel id) μ,
      onSphere μ h.1 = ρ

def roots (G : Frames per t a g) (y : Sigma Index) := Classical.epsilon (Represents G y)

theorem represents_roots {G : Frames per t a g} {y : Sigma Index} (hL : 0 < y.1) : Represents G y (roots G y) := by
  obtain ⟨μ,he,hp⟩ := (G.fixed y.1 y.2.1).empirical hL y.2.2
  exact Classical.epsilon_spec (show ∃ r, Represents G y r from ⟨_,μ,he,hp,rfl⟩)

theorem Represents.unique {G : Frames per t a g} {y : Sigma Index} (h : Represents G y ρ) (k : Represents G y κ) :
    ρ = κ := by
  obtain ⟨μ,_,hp,rfl⟩ := h
  obtain ⟨η,_,hq,rfl⟩ := k
  have hn : G.qSample y ≠ 0 := (G.fixed y.1 y.2.1 y.2.2).2.1
  have he : μ = η := hyperbolic_formula.log_unique (c:=0) hp hq
    (G.q_analytic y) hn (G.q_analytic y) hn rfl (Eventually.of_forall fun _ => (add_zero _).symm)
  subst η
  rfl

theorem sample_weak (e : Sample G d ν z B u m ρ) :
    Tendsto (fun n => roots G (u n)) atTop (𝓝 ρ) := by
  refine (Frames.Extracted.weak e).congr' (Eventually.of_forall ?_)
  intro n
  apply Represents.unique _ (represents_roots (Frames.Extracted.length e n))
  exact ⟨m n,Frames.Extracted.empirical e n,Frames.Extracted.potential e n,rfl⟩

theorem concentration {hs : c.strip} (h : Strong hs G d ν b z)
    (k : Candidate hs d ν b z κ) :
    Tendsto (roots G) (large (G.activeWeights d Lst)) (𝓝 κ) := by
  apply tendsto_def.mpr
  intro U hU
  change ∀ᶠ y in large (G.activeWeights d Lst), roots G y ∈ U
  by_contra hn
  obtain ⟨u,m,ρ,e,ht,_⟩ := h _ (not_eventually.mp hn)
  have he := (candidate e ht).unique k
  have hU' : U ∈ 𝓝 ρ := he.symm ▸ hU
  obtain ⟨n,hm⟩ := ((sample_weak e).eventually_mem hU').exists
  exact Frames.Extracted.event e n hm

theorem one_limit {hs : c.strip} (h : Strong hs G d ν b z) :
    ∃ ρ, Candidate hs d ν b z ρ ∧ Gap hs b z ρ ∧ FieldPair hs b z ρ ∧
      (∀ W, Integrable W → OddAE c b z W → Pair hs b z W ρ) ∧
      (z = 0 → PairZero hs b ρ) ∧
      Tendsto (roots G) (large (G.activeWeights d Lst)) (𝓝 ρ) := by
  obtain ⟨u,m,ρ,e,ht,hg,hf,hw,hz⟩ := h (fun _ => True) (Frequently.of_forall fun _ => trivial)
  have hr := candidate e ht
  exact ⟨ρ,hr,hg,hf,hw,hz,concentration h hr⟩

theorem both_limits {hs : c.strip} {φ : ℝ} {P : Frames true c.t φ 0}
    (h : Strong hs G d ν b z) (k : Strong hs P d ν b z) :
    ∃ ρ, Candidate hs d ν b z ρ ∧ Gap hs b z ρ ∧ FieldPair hs b z ρ ∧
      (∀ W, Integrable W → OddAE c b z W → Pair hs b z W ρ) ∧
      (z = 0 → PairZero hs b ρ) ∧
      Tendsto (roots G) (large (G.activeWeights d Lst)) (𝓝 ρ) ∧
      Tendsto (roots P) (large (P.activeWeights d Lst)) (𝓝 ρ) := by
  obtain ⟨ρ,hr,hg,hf,hw,hz,ht⟩ := one_limit h
  exact ⟨ρ,hr,hg,hf,hw,hz,ht,concentration k hr⟩


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.candidate
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.Candidate.unique
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.represents_roots
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.Represents.unique
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.sample_weak
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.concentration
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.one_limit
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.both_limits
end XXZ.StringsIX.Resonance.Opp.Absolute
end

/-! The same weak limit for both boundaries, all legal sector sequences and
all choices of couplings and twists at the ends, for a fixed reduced angle,
physical density and thermal coupling. The limit on the sphere retains
the possible endpoint masses. -/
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
variable {κ : FiniteMeasure (OnePoint ℂ)} {ν a g φ : ℝ}
  {m : (L : ℕ) → Fin (L+1)} {d e : Schedule Route.Interval}
local notation "Lst" => Route.last

theorem Candidate.change {hs : c.strip} (h : Candidate hs d ν b z ρ)
    (he : d.coupling Lst = e.coupling Lst) : Candidate hs e ν b z ρ := by
  refine ⟨h.total,h.node,?_⟩
  filter_upwards [h.tests] with x hx D hd
  have hh := hx D hd
  unfold Segment.Plane.normalized physicalRate at hh ⊢
  rwa [he] at hh

def Intrinsic (hs : c.strip) (ν b : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) :=
  ∃ (d : Schedule Route.Interval) (z : ℝ), d.coupling Lst = b ∧
    HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧ Candidate hs d ν b z ρ

theorem Intrinsic.unique {hs : c.strip} (h : Intrinsic hs ν b ρ) (k : Intrinsic hs ν b κ) :
    ρ = κ := by
  obtain ⟨d,z,hd,hz,hρ⟩ := h
  obtain ⟨e,x,he,hx,hκ⟩ := k
  have eq : z = x := (physical_derivative b (Real.cos c.t)).1.injective
    (hz.deriv.trans hx.deriv.symm)
  subst x
  exact (hρ.change (hd.trans he.symm)).unique hκ

def sourceLimit (hs : c.strip) (ν b : ℝ) :=
  Classical.epsilon (Intrinsic hs ν b)

theorem Intrinsic.eq_limit {hs : c.strip} (h : Intrinsic hs ν b ρ) :
    ρ = sourceLimit hs ν b :=
  h.unique (Classical.epsilon_spec ⟨ρ,h⟩)

structure Joint (hs : c.strip) (G : Frames false c.t a g) (P : Frames true c.t φ 0)
    (d : Schedule Route.Interval) (ν b z : ℝ) : Prop where
  open_strong : Strong hs G d ν b z
  twisted_strong : Strong hs P d ν b z
  source : Candidate hs d ν b z (sourceLimit hs ν b)
  gap : Gap hs b z (sourceLimit hs ν b)
  potential : FieldPair hs b z (sourceLimit hs ν b)
  integral : ∀ W, Integrable W → MidOdd c b z W → Pair hs b z W (sourceLimit hs ν b)
  half : ν = 1/2 → PairZero hs b (sourceLimit hs ν b)
  mass_free : ∀ k, finitePart (sourceLimit hs ν b)
    ((fun v => exp (v + offset c.t k)) '' central c.s) = 0
  open_limit : Tendsto (roots G) (large (G.activeWeights d Lst)) (𝓝 (sourceLimit hs ν b))
  twisted_limit : Tendsto (roots P) (large (P.activeWeights d Lst)) (𝓝 (sourceLimit hs ν b))

theorem joint {hs : c.strip} {G : Frames false c.t a g} {P : Frames true c.t φ 0}
    (hd : d.coupling Lst = b) (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hu : uniformBulk b z (Real.cos c.t)) (h : Strong hs G d ν b z) (k : Strong hs P d ν b z) :
    Joint hs G P d ν b z := by
  obtain ⟨ρ,hr,hg,hf,hw,h₀,h₁,h₂⟩ := both_limits h k
  have hρ : Intrinsic hs ν b ρ := ⟨d,z,hd,hz,hr⟩
  have he := hρ.eq_limit
  subst ρ
  refine ⟨h,k,hr,hg,hf,fun W hi ho => hw W hi ((mid_iff hs hu hi).mp ho),?_,
    hf.no_source hu,h₁,h₂⟩
  intro hn
  rw [hn,sub_self] at hz
  exact h₀ (half_field hz)

theorem gibbs (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false c.t a g) (P : Frames true c.t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k c.p c.s c.t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k c.p c.s c.t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      Joint hs G P d ν b z := by
  obtain ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,h₁,h₂⟩ :=
    actual hs hr ht hν hν' b a g φ hm hc
  have hu := bulk_cited hc b z (Real.cos c.t)
  exact ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,joint hB hD hu h₁ h₂⟩

theorem hot_gibbs (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2) (a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν)) :
    ∃ (G : Frames false c.t a g) (P : Frames true c.t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k c.p c.s c.t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k c.p c.s c.t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      z ≤ 0 ∧ HasDerivAt (pressure 0 (Real.cos c.t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = 0 ∧
      Joint hs G P d ν 0 z := by
  obtain ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,h₁,h₂⟩ :=
    actual_hot hs hr ht hν hν' a g φ hm
  have hu := bulk_zero z (Real.cos c.t)
  exact ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,joint hB hD hu h₁ h₂⟩


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.Candidate.change
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.Intrinsic.unique
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.Intrinsic.eq_limit
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.joint
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.gibbs
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.hot_gibbs
end XXZ.StringsIX.Resonance.Opp.Absolute
end
