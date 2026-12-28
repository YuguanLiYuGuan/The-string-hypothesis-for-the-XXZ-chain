import XXZ.PhaseFourStationFinal
import XXZ.PhaseFourTypicalFinal
import XXZ.PhaseFourGAnglePotentialObserved

/-! Occupation has been proved for the model, leaving the determinant
estimate for those same counts. -/
noncomputable section
open Filter MeasureTheory Real Set Metric
open scoped Topology ENNReal
namespace XXZ.Step70.Consequences
open Arithmetic Angles Angles.Potential
theorem support (hs : FixedPhysical)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) : Segment μ :=
  Step65.Station.support (statistics_of_fixed hs) hj hw

theorem mass (hs : FixedPhysical)
    {r : ℝ} (hr : 0 < r) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r :=
  Step65.Station.mass (statistics_of_fixed hs) hr

theorem lp (hs : FixedPhysical) {p : ℝ≥0∞} (hl : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) :=
  Step65.Station.lp (statistics_of_fixed hs) hl ht

theorem dimension_regular (hs : FixedPhysical) {a : ℚ} (ha : (a:ℝ) ∈ Ioo (0:ℝ) 1)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Tendsto (fun r => log ((μ:Measure ℂ).real (ball (point a:ℂ) r)) / log r)
      (𝓝[>] (0:ℝ)) (𝓝 1) :=
  Typical.dimension_of_typical (Step65.typical Step65.Station.integrated (Step65.Station.system.windows' (statistics_of_fixed hs))) ha hj hw

theorem compact_upper_regular (hs : FixedPhysical) {s : Set ℝ} (hc : IsCompact s)
    (hi : s ⊆ Ioo (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ s, Gfinite n a < G a + ε :=
  Typical.compact_upper (Step65.typical Step65.Station.integrated (Step65.Station.system.windows' (statistics_of_fixed hs))) hc hi hε

theorem moving (hs : FixedPhysical) : MovingIrrational :=
  Step65.Station.irrational_limit (statistics_of_fixed hs)

theorem thermal (hs : FixedPhysical) (hr : FixedRational) : ThermalLimit G :=
  Step65.Station.all_real (statistics_of_fixed hs) hr

end XXZ.Step70.Consequences
end
