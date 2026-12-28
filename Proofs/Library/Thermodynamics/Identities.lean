import XXZ.PhaseFourSiteXXXActual
import XXZ.PhaseFourIntLimit
import XXZ.PhaseFourTermMove

/-! The positive endpoint hypothesis is now discharged. The identities in
this module are for the primitive trace polynomial of the actual chain.
No estimate on the logarithm of an individual Bethe solution is used. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace XXZ.Step65
open Step61.Site Step70 Step70.Angles Step70.Relative Arithmetic
theorem positive : ∀ᶠ n in atTop, Det.AtPositive n :=
  Eventually.of_forall XXX.positive

theorem determinant (n : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ Det.poly n = Polynomial.C c * Angle.corrected n :=
  Mirror.determinant (XXX.positive n)

theorem normalization (n : ℕ) : Ray.calibrated n :=
  Mirror.comparison (XXX.positive n)

theorem constants : ∃ b : ℕ → ℝ, Constants b ∧ Lower b :=
  Integral.arithmetic_constants positive

theorem segment (h : TypicalJ) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) : Segment μ :=
  support_J (Eventually.of_forall normalization) h hj hw

theorem orders (h : TypicalJ) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r :=
  orders_J (Eventually.of_forall normalization) h hr

theorem lp (h : TypicalJ) {p : ℝ≥0∞} (hle : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) :=
  Integral.lp positive h hle ht

theorem typical (he : Termwise.evaluation) (hw : Termwise.windows) : TypicalJ :=
  (Termwise.moving positive he hw).typical

theorem moving (he : Termwise.evaluation) (hw : Termwise.windows)
    {C : ℝ} (hC : ∀ᶠ n in atTop, Near.IntervalEstimate n C) : MovingIrrational :=
  Integral.moving positive (Termwise.moving positive he hw) hC

end XXZ.Step65
end
