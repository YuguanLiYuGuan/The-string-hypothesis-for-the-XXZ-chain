import XXZ.ArithmeticValues
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One-sided passage to weak limits for logarithms. A strictly positive
lower bound must not be replaced by the nonnegativity of an integer test. -/
noncomputable section
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
namespace XXZ.Arithmetic
variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

private theorem lower_cut_tendsto (ν : Measure ℂ) {f : ℂ → ℝ}
    (hf : Continuous f) (hn : ∀ᵐ z ∂ν, 0 < f z)
    (hi : Integrable (fun z => Real.log (f z)) ν) :
    Tendsto (fun n : ℕ => ∫ z, Real.log (max (1 / ((n:ℝ)+1)) (f z)) ∂ν)
      atTop (𝓝 (∫ z, Real.log (f z) ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖Real.log (f z)‖) _ hi.norm
  · intro n
    filter_upwards [hn] with z hz
    rcases le_total (1 / ((n:ℝ)+1)) (f z) with h | h
    · simp only [max_eq_right h, le_refl]
    · have hl : 1 / ((n:ℝ)+1) ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)
      rw [max_eq_left h, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (Real.log_nonpos (by positivity) hl),
        abs_of_nonpos (Real.log_nonpos hz.le (h.trans hl))]
      exact neg_le_neg (Real.log_le_log hz h)
  · filter_upwards [hn] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hz)] with n h
    rw [max_eq_right (le_of_lt h)]
  · exact fun n => (Real.measurable_log.comp (measurable_const.max hf.measurable)).aestronglyMeasurable

/-- For any b strictly above the limiting log integral, the finite log
averages eventually lie below b. Zeros must be excluded in the finite sum. -/
theorem RootLimit.eventually_log_lt (d : RootLimit P μ) {f : ℂ → ℝ} (hf : Continuous f)
    (hpos : ∀ n, ∀ z ∈ (polyC (P n)).roots, 0 < f (z/2))
    (hn : ∀ᵐ z ∂(μ : Measure ℂ), 0 < f z)
    (hi : Integrable (fun z => Real.log (f z)) (μ : Measure ℂ))
    {b : ℝ} (hb : (∫ z, Real.log (f z) ∂(μ : Measure ℂ)) < b) :
    ∀ᶠ n in atTop, rootAvg (P n) (fun z => Real.log (f z)) < b := by
  obtain ⟨C,hC,hu,hu'⟩ := d.bounded f hf
  obtain ⟨k,hk⟩ := ((lower_cut_tendsto _ hf hn hi).eventually (gt_mem_nhds hb)).exists
  let a := 1 / ((k:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have hl : a ≤ C := le_trans (by unfold a; rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)) hC
  let F := cutLog f hf ha hl
  have hF : (∫ z, F z ∂(μ : Measure ℂ)) < b := by
    refine lt_of_eq_of_lt ?_ hk
    exact integral_congr_ae (hu'.mono fun z hz => cutLog_eq hz)
  filter_upwards [(d.integrals F).eventually (gt_mem_nhds hF)] with n h
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) h
  apply Multiset.sum_map_le_sum_map
  intro z hz
  unfold F
  rw [cutLog_eq (hu n z hz)]
  exact Real.log_le_log (hpos n z hz) (le_max_right ..)

end XXZ.Arithmetic
