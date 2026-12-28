import StringsIX.VertWeak
import StringsIX.NodeIXTogetherFrame
import StringsIX.PathZeros
import StringsIX.SelectPaths

/-! From actual sector bases to the two empirical measures, with
the distinct normalizations and the identical spectral displacements. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}

open Selection MeasureTheory
namespace Frames
variable (G : Frames per t a g) (d : Schedule T) (r₀ r : T)

theorem plane_regular {μ : Measure ℝ} [NullSingletonClass μ]
    {η : Measure (AddCircle (2*Real.pi))} :
    ∀ᵐ p ∂μ.prod η, (G.chain d r₀).Regular p := by
  cases per
  · exact G.table.open_regular d r₀ G.opens
  exact G.table.periodic_regular d r₀ G.twisted

theorem plane_angle : (G.chain d r₀).e.α = t := by cases per <;> rfl

def displacement (t : ℝ) (j : ℕ) : ℂ := (2*j-1)*(Complex.I*t)

def qSample (y : Sigma Index) :=
  Selection.polynomial per y.1 y.2.1 t a g (G.F y.1 y.2.1) (G.Q y.1 y.2.1) y.2.2

theorem plane_samples (y : Sigma Index) (p : Segment.Plane.Point) (D : ℕ) :
    (G.chain d r₀).Q r y p D = G.qSample y (2*Segment.Plane.spectral p + displacement t D) := by
  have hh : 2*(Segment.Plane.spectral p + D*(Complex.I*t))-Complex.I*t =
      2*Segment.Plane.spectral p + displacement t D := by unfold displacement; ring
  rw [← hh]
  cases per <;> rfl

theorem plane_scale (L : ℕ) : (G.chain d r₀).m L = passes per * L := by
  cases per
  · rfl
  change L = 1*L
  rw [one_mul]

theorem plane_empirical (y : Sigma Index) (hL : 0 < y.1) :
    ∃ m, Empirical per y.1 y.2.1 m ∧
      PotentialIdentity y.1 y.2.1 (passes per) (G.qSample y) (projectedKernel id) m ∧
      (G.chain d r₀).representsSamples r y m (displacement t) := by
  obtain ⟨m,hm,hi⟩ := (G.fixed y.1 y.2.1).empirical hL y.2.2
  exact ⟨m,hm,hi,Family.represent hi (G.plane_samples d r₀ r y) (G.plane_scale d r₀ y.1)⟩

#print axioms plane_regular
#print axioms plane_samples
#print axioms plane_empirical
end Frames
end XXZ.StringsIX.Resonance.Opp.General
end
