import XXZ.PhaseFourStationSystem
import XXZ.PhaseFourSiteNodeValues
import XXZ.PhaseFourDetNodeFinal

/-! Reattach the resonant fibers to the nonresonant intervals.
There is no residual disk or inverse hypothesis on this comparison. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Det Arithmetic Arithmetic.Near Step70 Step70.Shift Orbits
variable {n m : ℕ} {x δ b : ℝ}
open Step61.Site MeasureTheory Step70.Angles Step70.Termwise
open scoped ENNReal Topology
open Matrix

theorem node_disks : Nodes := node_bounds.disks

theorem comparison :
    ∃ C : ℝ, ∀ᶠ n in atTop, IntervalEstimate n C :=
  system.interval node_disks

theorem irrational_limit (hs : Statistics) : MovingIrrational :=
  system.moving hs node_disks

theorem all_real (hs : Statistics) (hr : FixedRational) : ThermalLimit G :=
  thermal hs node_disks hr

theorem rational_dimension (hs : Statistics) (hr : FixedRational)
    {a : ℚ} (ha : (a:ℝ) ∈ Ioo (0:ℝ) 1)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Tendsto (fun r => log ((μ:Measure ℂ).real (Metric.ball (point a:ℂ) r)) / log r)
      (𝓝[>] (0:ℝ)) (𝓝 1) :=
  Step70.Poisson.local_dimension_G (all_real hs hr) ha hj hw

end XXZ.Step65.Station
end
