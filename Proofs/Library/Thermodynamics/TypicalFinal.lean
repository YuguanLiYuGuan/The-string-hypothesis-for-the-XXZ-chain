import XXZ.PhaseFourStationSystem
import XXZ.PhaseFourTypicalDim

/-! The real support, mass and dimension results share the same
unresolved estimate on strings at regular irrational angles. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology
namespace XXZ.Step65.Station
open Arithmetic Step70 Step70.Angles
theorem dimension_regular (hs : Statistics) {a : ℚ} (ha : (a:ℝ) ∈ Ioo (0:ℝ) 1)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Tendsto (fun r => log ((μ:Measure ℂ).real (ball (point a:ℂ) r)) / log r)
      (𝓝[>] (0:ℝ)) (𝓝 1) :=
  Typical.dimension_of_typical (typical integrated (system.windows' hs)) ha hj hw

theorem compact_upper_regular (hs : Statistics) {s : Set ℝ} (hc : IsCompact s)
    (hi : s ⊆ Ioo (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ s, Gfinite n a < G a + ε :=
  Typical.compact_upper (typical integrated (system.windows' hs)) hc hi hε
end XXZ.Step65.Station
end
