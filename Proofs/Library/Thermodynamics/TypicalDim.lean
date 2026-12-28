import XXZ.PhaseFourTypicalBall
import XXZ.PhaseFourDimension

/-! Step 70. Rational local dimension from the almost-everywhere
determinant asymptotic. No exceptional angle is used as input. -/
noncomputable section
open MeasureTheory Filter Real Set Metric
open scoped Topology ENNReal
namespace XXZ.Step70.Typical
open Arithmetic Angles Relative Poisson
theorem upper_limits (hl : TypicalJ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ μ : ProbabilityMeasure ℂ,
      Tendsto (jointLaw ∘ j) atTop (𝓝 μ) →
      (μ:Measure ℂ).real (ball (x:ℂ) y) ≤ C*y*(1-log y) := by
  obtain ⟨C,hC,hv⟩ := upper_ball hl hx
  refine ⟨C,hC,?_⟩
  filter_upwards [hv,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with y h h₁ h₂ j hj μ hw
  have hy : y ∈ Ioc (0:ℝ) 1 := ⟨h₁,h₂⟩
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw
    (isOpen_ball (x:=(x:ℂ)) (ε:=y))
  have he : ∀ᶠ i in atTop, ((jointLaw ∘ j) i : Measure ℂ) (ball (x:ℂ) y) ≤
      ENNReal.ofReal (C*y*(1-log y)) := by
    filter_upwards [hj.eventually h] with i hi
    rw [←ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hi
  have hle := ht.trans ((liminf_le_liminf he).trans_eq (liminf_const _))
  have hp : 0 ≤ C*y*(1-log y) := mul_nonneg (mul_pos hC hy.1).le
    (by linarith [log_nonpos hy.1.le hy.2])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hp)

theorem dimension_of_typical (ht : TypicalJ) {a : ℚ} (ha : (a:ℝ) ∈ Ioo (0:ℝ) 1)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Tendsto (fun r => log ((μ:Measure ℂ).real (ball (point a:ℂ) r)) / log r)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hx := point_mem ha
  have he : angleOf (point a)*a.den = (a.num.natAbs:ℝ) := by
    rw [angleOf_point (Ioo_subset_Icc_self ha)]
    have h : (a:ℝ) * a.den = (a.num:ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast a.den_ne_zero)]
    have hp : 0 < (a.den:ℝ) := by exact_mod_cast a.pos
    simpa only [Nat.cast_natAbs, Int.cast_abs,abs_of_pos (mul_pos ha.1 hp)] using congrArg abs h
  obtain ⟨c,hc,hl⟩ := Typical.lower_limits ht hx a.pos he a.reduced
  obtain ⟨C,hC,hu⟩ := upper_limits ht hx
  apply dimension (m:=fun r => (μ:Measure ℂ).real (ball (point a:ℂ) r)) hc hC
  filter_upwards [hl,hu] with r h h'
  exact ⟨h j hj μ hw,h' j hj μ hw⟩

end XXZ.Step70.Typical
end
