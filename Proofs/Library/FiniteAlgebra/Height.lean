import XXZ.PhaseThreeTangentFinish
import XXZ.PhaseThreeOffAxis
import XXZ.PhaseThreeNear

/-! Step 26 §3 and step 61 §5. The primitive polynomial and the
unscaled determinants of integral order bases now have their own
leading coefficient estimates. Only the last corollaries involve
geometric hypotheses on the zeros. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace XXZ.Arithmetic
open Step22 Step33 Step37 Step61.Fixed

theorem leading_all : LeadingBound := Anchor.leading_bound.leading

theorem third_angle_all {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (2 * γ - ε) * dimR n * n ^ 2 ≤
      Real.log ‖(polyC (xxzPoly n)).eval 1‖ :=
  third_angle_lower Anchor.leading_bound hε

theorem of_radius (hr : RadiusBound) : JointBounds :=
  JointBounds.of_radius_leading hr leading_all

theorem limit_of_radius (hr : RadiusBound)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    JointLimit (fun k => j k + 2) μ :=
  jointLaw_limit hr leading_all hj hw

theorem jointLaw_away_of_geometry (hr : RadiusBound) (hs : ExteriorSupport) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ k in atTop,
      c ≤ (jointLaw k : Measure ℂ).real {z | ε < |z.im|} :=
  jointLaw_away_global hr hs Anchor.leading_bound

theorem Near.endpoint_sum_of_radius (hr : RadiusBound) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ((Near.zeros n).map Near.H).sum ≤ C * Near.W n :=
  Near.endpoint_sum_le hr leading_all

end XXZ.Arithmetic

