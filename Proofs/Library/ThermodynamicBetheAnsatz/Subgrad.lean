import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
Derivatives from subgradients.  A function with a subgradient at every point is differentiable where
the subgradient is continuous.  No convexity theorem is needed.
-/

open Set Filter
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA

/-- If g(x) is a subgradient of f at x for x near x₀, and g is continuous at x₀, then f'(x₀) = g(x₀). -/
theorem hasDerivAt_of_subgradient {f g : ℝ → ℝ} {x₀ : ℝ}
    (h : ∀ᶠ x in 𝓝 x₀, f x₀ + g x₀ * (x - x₀) ≤ f x ∧ f x + g x * (x₀ - x) ≤ f x₀)
    (hg : ContinuousAt g x₀) : HasDerivAt f (g x₀) x₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h, Metric.continuousAt_iff'.1 hg c hc] with x h1 h2
  rw [Real.dist_eq] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h3 : |(g x - g x₀) * (x - x₀)| ≤ c * |x - x₀| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
  have h4 := le_abs_self ((g x - g x₀) * (x - x₀))
  refine abs_le.2 ⟨?_, ?_⟩
  · have := abs_nonneg ((g x - g x₀) * (x - x₀))
    nlinarith [h1.1]
  · nlinarith [h1.2]

/-- An even function with subgradients g(x) at x ≤ 0 that tend to 0 at 0 has derivative 0 there. -/
theorem hasDerivAt_zero_of_even {f g : ℝ → ℝ} (he : ∀ x, f (-x) = f x)
    (h : ∀ x ≤ 0, f 0 ≤ f x ∧ f x + g x * (0 - x) ≤ f 0)
    (hg : Tendsto (fun x : ℝ => g (-|x|)) (𝓝 0) (𝓝 0)) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(Metric.tendsto_nhds.1 hg) c hc] with x h2
  rw [Real.dist_eq, sub_zero] at h2
  have e : f x = f (-|x|) := by
    rcases abs_choice x with h | h <;> rw [h]
    · exact (he x).symm
    · rw [neg_neg]
  obtain ⟨h3, h4⟩ := h (-|x|) (neg_nonpos.2 (abs_nonneg x))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_zero, sub_zero, sub_zero, e, abs_of_nonneg (sub_nonneg.2 h3)]
  have h5 : -(g (-|x|) * |x|) ≤ |g (-|x|)| * |x| := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le (g (-|x|))) (abs_nonneg x)
    linarith
  have h6 := mul_le_mul_of_nonneg_right h2.le (abs_nonneg x)
  have h7 : g (-|x|) * (0 - -|x|) = g (-|x|) * |x| := by ring
  linarith

#print axioms hasDerivAt_of_subgradient
#print axioms hasDerivAt_zero_of_even
end XXZ.AnnalsGibbs.TBA
