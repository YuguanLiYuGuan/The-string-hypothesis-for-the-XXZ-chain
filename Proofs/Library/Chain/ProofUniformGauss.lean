import Gauss

/-! Generalization of Gauss.lean to unrestricted lengths L n → ∞.
The two auxiliary estimates in Gauss are private. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace XXZ.AnnalsGibbs.Original.Uniform

variable {δ C c v : ℝ} {F : ℕ → ℝ → ℂ}

private theorem scaled_fourier_bound {n : ℕ} (hn : 0 < n) (hC : 0 ≤ C) (hc : 0 < c)
    (hnear : ∀ θ : ℝ, |θ| ≤ δ → ‖F n θ‖ ≤ C * exp (-c * n * θ^2))
    (hfar : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π → ‖F n θ‖ ≤ C * exp (-c * n))
    (t : ℝ) :
    ‖(Icc (-π) π).indicator (F n) (t / √(n : ℝ))‖ ≤
      C * exp (-min c (c / π^2) * t^2) := by
  let θ := t / √(n : ℝ)
  let d := min c (c / π^2)
  have hd : 0 < d := lt_min hc (by positivity)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have heq : (n : ℝ) * θ^2 = t^2 := by
    unfold θ
    rw [div_pow, sq_sqrt hn'.le]
    field_simp
  by_cases hθ : θ ∈ Icc (-π) π
  · rw [Set.indicator_of_mem hθ]
    rcases le_total |θ| δ with h | h
    · refine (hnear θ h).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
      rw [mul_assoc, heq]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)
    · have ha : |θ| ≤ π := abs_le.mpr hθ
      have hsq : θ^2 ≤ π^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ha _
      have hdθ : d * θ^2 ≤ c := calc
        d * θ^2 ≤ d * π^2 := mul_le_mul_of_nonneg_left hsq hd.le
        _ ≤ c := (le_div_iff₀ (by positivity : 0 < π^2)).mp (min_le_right _ _)
      refine (hfar θ h ha).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
      change -c * n ≤ -d * t^2
      rw [← heq]
      nlinarith [mul_le_mul_of_nonneg_right hdθ hn'.le]
  · rw [Set.indicator_of_notMem hθ, norm_zero]
    exact mul_nonneg hC (exp_pos _).le

private theorem gaussian_eval (hv : 0 < v) :
    (1 : ℂ) / (2 * π) * (∫ t : ℝ, (exp (-(v / 2) * t^2) : ℂ)) =
      1 / (√(2 * π * v) : ℂ) := by
  rw [integral_complex_ofReal, integral_gaussian]
  have hm : √(π / (v / 2)) * √(2 * π * v) = 2 * π := by
    rw [← Real.sqrt_mul (by positivity),
      show π / (v / 2) * (2 * π * v) = (2 * π)^2 by field_simp,
      Real.sqrt_sq (by positivity)]
  have h : 1 / (2 * π) * √(π / (v / 2)) = 1 / √(2 * π * v) := by
    rw [eq_div_iff (by positivity : √(2 * π * v) ≠ 0), mul_assoc, hm]
    field_simp
  exact_mod_cast h


/-- The Gaussian limit for the normalized Fourier integral. The two bounds
need only hold for sufficiently large n. -/
theorem gaussian_lengths {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (hC : 0 ≤ C) (hc : 0 < c) (hv : 0 < v)
    (hmeas : ∀ n, Measurable (F n))
    (hnear : ∀ᶠ n in atTop, ∀ θ : ℝ, |θ| ≤ δ → ‖F n θ‖ ≤ C * exp (-c * L n * θ^2))
    (hfar : ∀ᶠ n in atTop, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π → ‖F n θ‖ ≤ C * exp (-c * L n))
    (hlocal : ∀ t : ℝ, Tendsto (fun n => F n (t / √(L n : ℝ))) atTop
      (𝓝 (exp (-v * t^2 / 2) : ℂ))) :
    Tendsto (fun n : ℕ => (√(L n : ℝ) : ℂ) * (1 / (2 * π)) *
      ∫ θ in Icc (-π) π, F n θ) atTop (𝓝 (1 / (√(2 * π * v) : ℂ))) := by
  let G (n : ℕ) (t : ℝ) := (Icc (-π) π).indicator (F n) (t / √(L n : ℝ))
  have hi : Tendsto (fun n => ∫ t : ℝ, G n t) atTop
      (𝓝 (∫ t : ℝ, (exp (-(v / 2) * t^2) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => C * exp (-min c (c / π^2) * t^2)) ?_ ?_
      ((integrable_exp_neg_mul_sq (lt_min hc (by positivity))).const_mul C) ?_
    · exact Eventually.of_forall fun n =>
        (((hmeas n).indicator measurableSet_Icc).comp
          (measurable_id.div_const (√(L n : ℝ)))).aestronglyMeasurable
    · filter_upwards [hL.eventually (eventually_gt_atTop 0), hnear, hfar] with n hn hnear' hfar'
      exact ae_of_all _ (scaled_fourier_bound (F:=fun _ => F n) hn hC hc hnear' hfar')
    · filter_upwards with t
      have ht : Tendsto (fun n : ℕ => t / √(L n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hL))
      rw [show -(v / 2) * t^2 = -v * t^2 / 2 by ring]
      refine (hlocal t).congr' ?_
      filter_upwards [ht.eventually (Icc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)] with n hn
      exact (Set.indicator_of_mem hn (F n)).symm
  have h := hi.const_mul ((1 : ℂ) / (2 * π))
  rw [gaussian_eval hv] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold G
  rw [Measure.integral_comp_div, abs_of_nonneg (sqrt_nonneg _),
    integral_indicator measurableSet_Icc, Complex.real_smul]
  ring

#print axioms gaussian_lengths
end XXZ.AnnalsGibbs.Original.Uniform
end
