import XXZ.PhaseThreeAxis
import XXZ.PhaseThreeRadiusResult

/-! Direct corollaries for the primitive joint discriminant of the actual
open chain. Only the last two results assume an exterior estimate. -/
open Filter MeasureTheory
open scoped Topology
namespace XXZ.Arithmetic

theorem bounds_all : JointBounds := of_radius radiusBound

theorem all_limits {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    JointLimit (fun k => j k + 2) μ := limit_of_radius radiusBound hj hw

theorem Near.endpoint_sum_all :
    ∃ C : ℝ, ∀ᶠ n in atTop, ((Near.zeros n).map Near.H).sum ≤ C * Near.W n :=
  Near.endpoint_sum_of_radius radiusBound

theorem jointLaw_away_axis (h : AxisExclusion) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ k in atTop,
      c ≤ (jointLaw k : Measure ℂ).real {z | ε < |z.im|} :=
  away_of_axis radiusBound h

theorem jointLaw_away_explicit (h : ExteriorSupport) :
    ∀ᶠ k in atTop,
      0.00000000018 ≤ (jointLaw k : Measure ℂ).real {z | 0.00000000000000000001 < |z.im|} :=
  off_axis_improved radiusBound h

end XXZ.Arithmetic

