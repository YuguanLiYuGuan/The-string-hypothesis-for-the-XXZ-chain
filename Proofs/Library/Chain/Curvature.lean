import CurvatureLimit

/-! Positive curvature from the strict inequality off the real axis.
Subtracting the tangent preserves the comparison. The first nonzero
term of the remainder has degree at least two by differentiation and
degree at most two by comparison on rays. -/
noncomputable section
open Filter Set
open scoped Real Topology
namespace XXZ.AnnalsGibbs.Original
namespace Curvature

variable {z : ℂ} {f g : ℂ → ℂ}

theorem factor_deriv (hg : AnalyticAt ℂ g z)
    (he : f =ᶠ[𝓝 z] fun w => (w - z) * g w) :
    deriv f =ᶠ[𝓝 z] fun w => g w + (w - z) * deriv g w := by
  refine he.deriv.trans ?_
  filter_upwards [hg.eventually_analyticAt] with w hw
  simpa only [one_mul] using!
    (((hasDerivAt_id' w).sub_const z).mul hw.differentiableAt.hasDerivAt).deriv

theorem second_deriv_at_double_zero (hg : AnalyticAt ℂ g z)
    (he : f =ᶠ[𝓝 z] fun w => (w - z) ^ 2 * g w) :
    deriv (deriv f) z = 2 * g z := by
  let u := fun w => (w - z) * g w
  have hu : AnalyticAt ℂ u z := (analyticAt_id.sub analyticAt_const).mul hg
  have h1 : f =ᶠ[𝓝 z] fun w => (w - z) * u w := by
    simpa only [u,pow_two,mul_assoc] using he
  have h2 := factor_deriv hu h1
  have h3 : deriv u z = g z := by
    simpa only [sub_self,zero_mul,add_zero] using
      (factor_deriv (f := u) hg (Filter.EventuallyEq.refl _ _)).eq_of_nhds
  rw [h2.deriv_eq]
  have hh := (hu.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id' z).sub_const z).mul hu.deriv.differentiableAt.hasDerivAt)).deriv
  simpa only [sub_self,zero_mul,add_zero,one_mul,h3,two_mul] using! hh

theorem order_ge_two (hf : AnalyticAt ℂ f z) (hf0 : f z = 0) (hf1 : deriv f z = 0)
    {n : ℕ} (hg : AnalyticAt ℂ g z) (hc : g z ≠ 0)
    (he : f =ᶠ[𝓝 z] fun w => (w - z) ^ n * g w) : 2 ≤ n := by
  have ho : analyticOrderAt f z = n := hf.analyticOrderAt_eq_natCast.mpr ⟨g,hg,hc,he⟩
  have hl : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt f z := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa using hf0
    · simpa using hf1
  rw [ho] at hl
  exact_mod_cast hl

theorem positive_of_zero_deriv {x : ℝ} (hf : AnalyticAt ℂ f (x : ℂ))
    (h0 : f x = 0) (h1 : deriv f x = 0)
    (h : ∀ᶠ w in 𝓝 (x : ℂ), w.im ≠ 0 → (f w).re < (f w.re).re) :
    ∃ v : ℝ, 0 < v ∧ deriv (deriv f) x = v := by
  obtain ⟨n,g,hg,hc,he⟩ :=
    hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr (nonzero_germ h)
  simp only [smul_eq_mul] at he
  have h2 := order_ge_two hf h0 h1 hg hc he
  obtain ⟨hn,r,hr,heq⟩ :=
    degree_two h2 hc (projected_leading_term hg.continuousAt he h)
  subst n
  refine ⟨2*r,by positivity,?_⟩
  rw [second_deriv_at_double_zero hg he,heq]
  push_cast
  rfl

end Curvature

variable {f : ℂ → ℂ} {z : ℝ}

theorem real_axis_deriv (hf : AnalyticAt ℂ f (z : ℂ))
    (hr : ∀ᶠ t : ℝ in 𝓝 z, (f t).im = 0) :
    deriv f z = ((deriv f z).re : ℂ) := by
  have hd := hf.differentiableAt.hasDerivAt
  apply hd.comp_ofReal.unique
  refine hd.real_of_complex.ofReal_comp.congr_of_eventuallyEq ?_
  filter_upwards [hr] with t ht
  exact Complex.ext rfl ht

/-- At a real point, an analytic function which is real on the real
axis and has strictly smaller real part off that axis at fixed real
coordinate has positive second derivative. -/
theorem vertical_curvature (hf : AnalyticAt ℂ f (z : ℂ))
    (hr : ∀ᶠ t : ℝ in 𝓝 z, (f t).im = 0)
    (h : ∀ᶠ w in 𝓝 (z : ℂ), w.im ≠ 0 → (f w).re < (f w.re).re) :
    ∃ v : ℝ, 0 < v ∧ deriv (deriv f) z = v := by
  let u := (deriv f z).re
  have hu : deriv f z = (u : ℂ) := real_axis_deriv hf hr
  let g := fun w : ℂ => f w - f z - (w - z) * (u : ℂ)
  have hg : AnalyticAt ℂ g (z : ℂ) :=
    (hf.sub analyticAt_const).sub ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)
  have hd : deriv g =ᶠ[𝓝 (z : ℂ)] fun w => deriv f w - (u : ℂ) := by
    filter_upwards [hf.eventually_analyticAt] with w hw
    simpa only [one_mul] using!
      ((hw.differentiableAt.hasDerivAt.sub_const (f z)).sub
        (((hasDerivAt_id' w).sub_const (z : ℂ)).mul_const (u : ℂ))).deriv
  have h0 : g z = 0 := by simp [g]
  have h1 : deriv g z = 0 := by rw [hd.eq_of_nhds,hu,sub_self]
  have h2 : deriv (deriv g) z = deriv (deriv f) z := by
    rw [hd.deriv_eq]
    exact (hf.deriv.differentiableAt.hasDerivAt.sub_const (u : ℂ)).deriv
  rw [← h2]
  refine Curvature.positive_of_zero_deriv hg h0 h1 ?_
  filter_upwards [h] with w hw hi
  simpa only [g,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,sub_lt_sub_iff_right] using hw hi

end XXZ.AnnalsGibbs.Original
