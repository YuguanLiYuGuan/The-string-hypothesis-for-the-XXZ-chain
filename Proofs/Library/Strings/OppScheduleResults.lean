import StringsIX.OppScheduleTransfer
import StringsIX.OppSchedulePoint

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

theorem open_integral (G : Frames false t a g)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (h : Thermal d r₀ t z ν)
    (hc : (∀ r, BergamaschiChen (linkTemperature (d.coupling r) (z r) (Real.cos t))) ∨
      d.coupling = fun _ => 0)
    (hz : p.1 ≠ 0) (hT : test t (M+2) p) :
    (G.table.openSystem d r₀ (Ends.mk t a g)).Vertical
      (G.table.openValue (Ends.mk t a g)) (G.table.openRight (Ends.mk t a g))
      (physicalRate t d z) p M := by
  have hX := Cut.obtain_cut hz hT
  let X := hX.some
  refine ⟨X.w,X.n,X.side,(fun r => X.D (d.coupling r) (z r)),X.inside.1,X.lift_eq,
    X.continuity h hc,fun _ hs => by rw [Ends.coordinates]; exact X.start_value h hs,Cut.rate_eq hX d z,
    fun r => ⟨G.invAt X,?_⟩⟩
  have hs : (G.table.openSystem d r₀ (Ends.mk t a g)).scale =
      fun j => scale false j.1 := by
    funext j
    change ((2*j.1:ℕ):ℝ) = 2*j.1
    norm_cast
  rw [hs]
  exact G.difference_table X hn ht h r

theorem periodic_integral (G : Frames true t a g)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (h : Thermal d r₀ t z ν)
    (hc : (∀ r, BergamaschiChen (linkTemperature (d.coupling r) (z r) (Real.cos t))) ∨
      d.coupling = fun _ => 0)
    (hz : p.1 ≠ 0) (hT : test t (M+2) p) :
    (G.table.periodicSystem d r₀ t a).Vertical
      (G.table.periodicValue t a) (G.table.periodicRight t a)
      (physicalRate t d z) p M := by
  have hX := Cut.obtain_cut hz hT
  let X := hX.some
  refine ⟨X.w,X.n,X.side,(fun r => X.D (d.coupling r) (z r)),X.inside.1,X.lift_eq,
    X.continuity h hc,fun _ hs => by rw [Ends.coordinates]; exact X.start_value h hs,Cut.rate_eq hX d z,
    fun r => ⟨G.invAt X,?_⟩⟩
  exact G.difference_table X hn ht h r

local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
variable [PreconnectedSpace T] {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {η : Measure (AddCircle (2*Real.pi))} [η.IsAddHaarMeasure]

theorem open_results (G : Frames false t a g)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (h : Thermal d r₀ t z ν)
    (hc : (∀ r, BergamaschiChen (linkTemperature (d.coupling r) (z r) (Real.cos t))) ∨
      d.coupling = fun _ => 0) :
    ∀ᵐ p ∂μ.prod η, (G.table.openSystem d r₀ (Ends.mk t a g)).Results (physicalRate t d z) p := by
  apply G.table.open_vertical d r₀ G.opens ht
  have hne : ∀ᵐ p ∂μ.prod η, p.1 ≠ (0:ℝ) := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  exact hne.mono fun p hp _ hT => G.open_integral hn ht h hc hp hT

theorem periodic_results (G : Frames true t a g)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (h : Thermal d r₀ t z ν)
    (hc : (∀ r, BergamaschiChen (linkTemperature (d.coupling r) (z r) (Real.cos t))) ∨
      d.coupling = fun _ => 0) :
    ∀ᵐ p ∂μ.prod η, (G.table.periodicSystem d r₀ t a).Results (physicalRate t d z) p := by
  apply G.table.periodic_vertical d r₀ G.twisted
  have hne : ∀ᵐ p ∂μ.prod η, p.1 ≠ (0:ℝ) := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  exact hne.mono fun p hp _ hT => G.periodic_integral hn ht h hc hp hT

#print axioms open_results
#print axioms periodic_results
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end
