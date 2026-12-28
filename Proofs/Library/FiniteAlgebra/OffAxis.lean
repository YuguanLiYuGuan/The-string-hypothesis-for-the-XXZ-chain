import XXZ.PhaseThreeTailRank
import XXZ.PhaseThreeRankReal
import XXZ.PhaseThreeLeading

/-! The qualitative off-axis conclusion obtained from X=1.
Only the three global inputs listed below remain. In particular no rank,
spectral tail, simplicity, numerical or positivity assumption occurs. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace XXZ.Arithmetic
open Step22 Step33 Step37 Step61.Fixed

def ExteriorSupport : Prop :=
  ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ μ : ProbabilityMeasure ℂ,
    Tendsto (jointLaw ∘ j) atTop (𝓝 μ) → ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀

theorem third_angle_lower (hL : OrderLeadingBound) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (2 * γ - ε) * dimR n * n ^ 2 ≤
      Real.log ‖(polyC (xxzPoly n)).eval 1‖ :=
  eventually_log_atOne hL rankAtOne_eventually compressedTail_eventually hε

theorem jointLaw_away_global (hr : RadiusBound) (hs : ExteriorSupport)
    (hL : OrderLeadingBound) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ k in atTop,
      c ≤ (jointLaw k : Measure ℂ).real {z | ε < |z.im|} :=
  jointLaw_away_of_rank hr hL.leading hs hL rankAtOne_eventually

end XXZ.Arithmetic

