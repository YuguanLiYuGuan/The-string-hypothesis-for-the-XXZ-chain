import XXZ.PhaseFourLaw
import XXZ.PhaseFourGAngleJump

/-! Consequences for the actual open chain of the determinant limit.
The finite spectral assertion is explicit. Differentiability at irrational
points, failure at rational points and continuity are proved independently. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace XXZ.Step70
open Arithmetic Angles

theorem corners_G : RationalCorners G :=
  fun a ha h => (differentiableAt_G_iff ha).mp h ⟨a,rfl⟩

theorem identity_G (hl : ThermalLimit G) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ))
    {q : ℝ} (hq : Tendsto (fun k => density (j k+2)) atTop (𝓝 q)) :
    PotentialIdentity μ q G := thermal_identity hj hw hq hl continuousOn_G

theorem segment_G (hl : ThermalLimit G) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Segment μ := limit_segment hl continuousOn_G corners_G j hj μ hw

theorem support_G (hl : ThermalLimit G) (he : ExteriorSupport)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Segment μ ∧ (μ : Measure ℂ).support ⊆ S₀ :=
  joint_support hl continuousOn_G corners_G he hj hw

theorem mass_G (hl : ThermalLimit G) {r : ℝ} (h : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c ≤ (jointLaw k : Measure ℂ).real (ball (x:ℂ) r) :=
  uniform_mass (limit_segment hl continuousOn_G corners_G) h

theorem orders_G (hl : ThermalLimit G) {r : ℝ} (h : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r :=
  actual_orders hl continuousOn_G corners_G h

end XXZ.Step70

