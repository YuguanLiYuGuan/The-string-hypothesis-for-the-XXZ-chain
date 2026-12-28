import StringsIX.VertFixed

/-! In the absence of interactions the field alone suffices to go
from the origin to the desired density. Both open and periodic
potential differences follow for arbitrary fixed Bethe frames. -/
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
open MeasureTheory AnnalsGibbs.Gibbs
open Segment.Plane.Origin
namespace Hot
open Route Step61.Site.Fusion.Spin.MetricForm.Line Gibbs.Centered
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
theorem thermal_path (t : ℝ) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν)) :
    ∃ (z : ℝ) (d : Schedule Interval), z ≤ 0 ∧
      HasDerivAt (pressure 0 (Real.cos t)) (ν-1/2) z ∧
      d.m last = m ∧ d.coupling = (fun _ => 0) ∧
      Thermal d first t (field z) (freq 0 t z) := by
  obtain ⟨z,⟨hz,hu⟩,_⟩ := field_unique 0 (Real.cos t) hν hν'
  have hc (r : Interval) : uniformBulk (coupling 0 r) (field z r) (Real.cos t) := by
    simpa [coupling] using bulk_zero (field z r) (Real.cos t)
  obtain ⟨d,hM,hd,h⟩ := route_of_bulk hz hu hν hν' hm hc
  exact ⟨z,d,hz,hu,hM,hd.trans (by funext r; simp [coupling]),h⟩

theorem initial_rate (d : Schedule Interval) (z : ℝ) (hd : d.coupling last = 0)
    (hz : z = 0) {p : Point} (hp : p.1 ≠ 0) (M : ℕ) (hT : test t (M+2) p) :
    physicalRate t d (field z) (M+2) last p =
      Segment.weight (M+2) * (H t p (M+2) - H t p 0) := by
  have hx := Cut.obtain_cut hp hT
  let X := hx.some
  rw [Cut.rate_eq hx,hd,show field z last = 0 by simp [Route.field,hz]]
  have he := Origin.evaluate M (Twisted.grid t) X.inside.1 X.lift_eq X.side
  refine Eq.trans ?_ he
  unfold Cut.rate
  apply congrArg (fun r : ℝ => (H t p (M+2) - H t p 0)/2 + r)
  apply intervalIntegral.integral_congr
  intro u hu
  rw [show (Twisted.grid t).η = anisotropy t from mul_comm _ _]
  change (X.D 0 0 u).im =
    (Origin.insertion (M+1) (anisotropy t) (vertical X.v u)).im
  rw [Cut.D,centre_origin X.hi (scalar_ne (X.pass hu).1 (M+1) t)]

#print axioms thermal_path
#print axioms initial_rate
end Hot
end XXZ.StringsIX.Resonance.Opp.General
end
