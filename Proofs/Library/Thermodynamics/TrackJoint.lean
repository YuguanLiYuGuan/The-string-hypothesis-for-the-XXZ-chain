import XXZ.PhaseFourTrackPhysical
import XXZ.PhaseFourTypicalObserved

/-! Consequences of step 70 for the saturated joint trace polynomial.
No rational-angle pointwise convergence hypothesis is needed here.
The variable in the complex plane is the physical anisotropy Δ. -/
noncomputable section
open Filter MeasureTheory Real Set Metric
open scoped Topology ENNReal
namespace XXZ.Step70.Joint
open Arithmetic Angles Angles.Potential

theorem statistics : Step65.Station.Statistics :=
  statistics_of_fixed actual_windows

theorem moving : MovingIrrational := Consequences.moving actual_windows

theorem irrational {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) :
    Tendsto (fun n => Gfinite n a) atTop (𝓝 (G a)) :=
  moving a ha hi id tendsto_id _ tendsto_const_nhds

theorem lp {p : ℝ≥0∞} (hl : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) :=
  Consequences.lp actual_windows hl ht

theorem compact_upper {s : Set ℝ} (hc : IsCompact s)
    (hi : s ⊆ Ioo (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ s, Gfinite n a < G a + ε :=
  Consequences.compact_upper_regular actual_windows hc hi hε

theorem support {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    ∀ x ∈ Icc (-1:ℝ) 1, (x:ℂ) ∈ (μ:Measure ℂ).support :=
  Consequences.support actual_windows hj hw

theorem mass {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c ≤ (jointLaw n : Measure ℂ).real (ball (x:ℂ) r) :=
  uniform_mass (fun _ hj _ hw => support hj hw) hr

theorem orders {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r :=
  Consequences.mass actual_windows hr

theorem dimension {a : ℚ} (ha : (a:ℝ) ∈ Ioo (0:ℝ) 1)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Tendsto (fun r => log ((μ:Measure ℂ).real (ball (point a:ℂ) r)) / log r)
      (𝓝[>] (0:ℝ)) (𝓝 1) :=
  Consequences.dimension_regular actual_windows ha hj hw

theorem thermal_of_rational (hr : FixedRational) : ThermalLimit G :=
  all_fixed hr moving

end XXZ.Step70.Joint
end
