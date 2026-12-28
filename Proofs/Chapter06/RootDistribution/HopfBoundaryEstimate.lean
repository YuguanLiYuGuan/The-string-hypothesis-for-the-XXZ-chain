import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-!
The minimum principle used at a tie (13b_precision.tex:160-166, 182-184).

`harnack_lower`, `harnack_ball`: Harnack's lower bound in a disc, from Poisson's formula.  `hopf`: Hopf's boundary point lemma: a
positive harmonic function on a disc grows at least linearly with the distance from the boundary.  `min_principle`: a function
that is positive and harmonic on both open half-discs around a real point and whose normal derivative has a nonpositive jump there
is positive at this point.
-/

set_option autoImplicit false

namespace XXZ.AnnalsGibbs.TBA.Original

open Complex Metric Real InnerProductSpace Filter Topology

/-- Harnack's lower bound: `f` is harmonic in the disc `|z - c| < R`, continuous on the closed disc, nonnegative on the circle. -/
theorem harnack_lower {f : ℂ → ℝ} {c w : ℂ} {R : ℝ} (hf : HarmonicContOnCl f (ball c R)) (h0 : ∀ z ∈ sphere c R, 0 ≤ f z)
    (hw : w ∈ ball c R) : (R - ‖w - c‖) / (R + ‖w - c‖) * f c ≤ f w := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hd : ‖w - c‖ < R := by simpa [dist_eq_norm] using hw
  have hcont : ContinuousOn f (sphere c R) := hf.continuousOn_ball.mono sphere_subset_closedBall
  have hi : CircleIntegrable f c R := hcont.circleIntegrable hR.le
  have hm : Real.circleAverage f c R = f c := by
    exact InnerProductSpace.HarmonicContOnCl.circleAverage_eq (by rwa [abs_of_pos hR])
  have hP : ContinuousOn (fun z => poissonKernel c w z * f z) (sphere c R) := by
    refine ContinuousOn.mul ?_ hcont
    have c1 : Continuous fun z : ℂ => ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 := by fun_prop
    have c2 : Continuous fun z : ℂ => ‖(z - c) - (w - c)‖ ^ 2 := by fun_prop
    refine c1.continuousOn.div c2.continuousOn fun z hz => ?_
    have hz' : ‖z - c‖ = R := by simpa [dist_eq_norm] using hz
    have : z - c ≠ w - c := fun h => by rw [h] at hz'; exact hd.ne hz'
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 this))
  have hint := hP.circleIntegrable hR.le
  have key := hf.circleAverage_poissonKernel_smul hw
  have e : Real.circleAverage (fun z => (R - ‖w - c‖) / (R + ‖w - c‖) * f z) c R = (R - ‖w - c‖) / (R + ‖w - c‖) * f c := by
    have := Real.circleAverage_fun_smul (a := (R - ‖w - c‖) / (R + ‖w - c‖)) (f := f) (c := c) (R := R)
    simpa [smul_eq_mul, hm] using this
  rw [← e, ← key]
  refine Real.circleAverage_mono ((hcont.const_smul ((R - ‖w - c‖) / (R + ‖w - c‖))).circleIntegrable hR.le) hint fun z hz => ?_
  rw [abs_of_pos hR] at hz
  have h1 := le_re_herglotzRieszKernel hz hw
  have h2 : poissonKernel c w z = ((z - c + (w - c)) / ((z - c) - (w - c))).re := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]; rfl
  show (R - ‖w - c‖) / (R + ‖w - c‖) * f z ≤ poissonKernel c w z • f z
  rw [smul_eq_mul, h2]
  exact mul_le_mul_of_nonneg_right h1 (h0 z hz)

/-- Harnack's lower bound for a positive harmonic function on an open disc; nothing is assumed on the boundary. -/
theorem harnack_ball {f : ℂ → ℝ} {c w : ℂ} {ρ : ℝ} (hf : HarmonicOnNhd f (ball c ρ)) (h0 : ∀ z ∈ ball c ρ, 0 < f z)
    (hw : w ∈ ball c ρ) : (ρ - ‖w - c‖) / (ρ + ‖w - c‖) * f c ≤ f w := by
  have hd : ‖w - c‖ < ρ := by simpa [dist_eq_norm] using hw
  have hn := norm_nonneg (w - c)
  have step : ∀ R ∈ Set.Ioo ‖w - c‖ ρ, (R - ‖w - c‖) / (R + ‖w - c‖) * f c ≤ f w := fun R hR => by
    have hsub : closedBall c R ⊆ ball c ρ := closedBall_subset_ball hR.2
    refine harnack_lower (HarmonicOnNhd.harmonicContOnCl fun z hz => hf z (hsub (closure_ball_subset_closedBall hz)))
      (fun z hz => (h0 z (hsub (sphere_subset_closedBall hz))).le) ?_
    rw [mem_ball, dist_eq_norm]; exact hR.1
  have hlim : Tendsto (fun R : ℝ => (R - ‖w - c‖) / (R + ‖w - c‖) * f c) (𝓝[<] ρ) (𝓝 ((ρ - ‖w - c‖) / (ρ + ‖w - c‖) * f c)) := by
    generalize ‖w - c‖ = d at *
    have h1 : ContinuousAt (fun R : ℝ => R - d) ρ := by fun_prop
    have h2 : ContinuousAt (fun R : ℝ => R + d) ρ := by fun_prop
    exact ((h1.div h2 (by linarith)).mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsLT hd] with R hR using step R hR)

/-- Hopf's boundary point lemma: a positive harmonic function on the disc with centre `c` and radius `ρ` is at least `f(c) y / 2ρ`
at distance `y` from the boundary. -/
theorem hopf {f : ℂ → ℝ} {c w : ℂ} {ρ y : ℝ} (hf : HarmonicOnNhd f (ball c ρ)) (h0 : ∀ z ∈ ball c ρ, 0 < f z)
    (hy : 0 < y) (hw : ‖w - c‖ = ρ - y) : f c / (2 * ρ) * y ≤ f w := by
  have hn := norm_nonneg (w - c)
  have hρ : 0 < ρ := by linarith
  have h1 := harnack_ball hf h0 (w := w) (by rw [mem_ball, dist_eq_norm, hw]; linarith)
  have hfc := h0 c (mem_ball_self hρ)
  refine le_trans ?_ h1
  rw [hw, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hfc hy, mul_pos (mul_pos hfc hy) hy]

/-- A linear lower bound near `0` bounds the one-sided derivative from below. -/
theorem le_deriv_right {g : ℝ → ℝ} {k ρ P : ℝ} (hρ : 0 < ρ) (h : ∀ y, 0 < y → y < ρ → k * y ≤ g y) (hz : g 0 = 0)
    (hd : HasDerivWithinAt g P (Set.Ioi 0) 0) : k ≤ P := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 hd
  rw [Set.sdiff_singleton_eq_self (by simp)] at hs
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with y hy
  rw [slope_def_field, hz, sub_zero, sub_zero, le_div_iff₀ hy.1]
  exact h y hy.1 hy.2

/-- The minimum principle at a tie (13b_precision.tex:160-166).  `B` is positive and harmonic on the two open half-discs around
the real point `x₀`; on the normal through `x₀` it is continuous at height `0` and has the one-sided derivatives `P` (from above)
and `M` (from below), whose jump `P - M` is not positive.  Then `B(x₀, 0) > 0`: at a zero Hopf's lemma would give `P > 0 > M`. -/
theorem min_principle {B : ℂ → ℝ} {x₀ r P M : ℝ} (hr : 0 < r)
    (hf : HarmonicOnNhd B {z | dist z (x₀ : ℂ) < r ∧ z.im ≠ 0}) (h0 : ∀ z, dist z (x₀ : ℂ) < r → z.im ≠ 0 → 0 < B z)
    (hP : HasDerivWithinAt (fun y : ℝ => B (x₀ + y * I)) P (Set.Ioi 0) 0)
    (hM : HasDerivWithinAt (fun y : ℝ => B (x₀ + y * I)) M (Set.Iio 0) 0) (hj : P ≤ M) : 0 < B x₀ := by
  have hρ : 0 < r / 2 := by linarith
  have hge : 0 ≤ B x₀ := by
    have h1 : Tendsto (fun y : ℝ => B (x₀ + y * I)) (𝓝[>] 0) (𝓝 (B x₀)) := by
      have := hP.continuousWithinAt.tendsto
      simpa using this
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with y hy
    refine (h0 _ ?_ (by simpa using hy.1.ne')).le
    simpa [dist_eq_norm, abs_of_pos hy.1] using hy.2
  refine lt_of_le_of_ne hge fun hzero => ?_
  -- the disc of radius r/2 in the half-disc on the side s = ±1, tangent to the real line at x₀
  have side : ∀ s : ℝ, |s| = 1 → ∃ k, 0 < k ∧ ∀ y, 0 < y → y < r / 2 → k * y ≤ B (x₀ + (s * y : ℝ) * I) := fun s hs => by
    set c : ℂ := x₀ + (s * (r / 2) : ℝ) * I with hc
    have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    have hin : ∀ z ∈ ball c (r / 2), dist z (x₀ : ℂ) < r ∧ z.im ≠ 0 := fun z hz => by
      have h1 : dist c (x₀ : ℂ) = r / 2 := by
        simp only [hc, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [hs, one_mul, abs_of_pos hρ]
      refine ⟨by linarith [dist_triangle z c (x₀ : ℂ), mem_ball.1 hz], fun h => ?_⟩
      have h2 : |(z - c).im| < r / 2 := (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using hz)
      have h3 : (z - c).im = -(s * (r / 2)) := by simp [hc, h]
      rw [h3, abs_neg, abs_mul, hs, one_mul, abs_of_pos hρ] at h2
      exact lt_irrefl _ h2
    refine ⟨B c / (2 * (r / 2)), div_pos (h0 c (hin c (mem_ball_self hρ)).1 (hin c (mem_ball_self hρ)).2) (by linarith),
      fun y hy hy' => hopf (fun z hz => hf z (hin z hz)) (fun z hz => h0 z (hin z hz).1 (hin z hz).2) hy ?_⟩
    have : (x₀ + (s * y : ℝ) * I : ℂ) - c = ((s * (y - r / 2) : ℝ) : ℂ) * I := by simp only [hc]; push_cast; ring
    rw [this, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_sub_comm,
      abs_of_pos (by linarith)]
  obtain ⟨k, hk, h1⟩ := side 1 (by simp)
  obtain ⟨k', hk', h2⟩ := side (-1) (by simp)
  have hPk : k ≤ P := le_deriv_right hρ (fun y hy hy' => by simpa using h1 y hy hy') (by simpa using hzero.symm) hP
  have hMk : k' ≤ -M := by
    refine le_deriv_right (g := fun y : ℝ => B (x₀ + (-y : ℝ) * I)) hρ (fun y hy hy' => by simpa using h2 y hy hy')
      (by simpa using hzero.symm) ?_
    have hneg : HasDerivWithinAt (fun y : ℝ => -y) (-1) (Set.Ioi 0) 0 := (hasDerivAt_neg 0).hasDerivWithinAt
    have := HasDerivWithinAt.scomp (t' := Set.Iio 0) (0 : ℝ) (h := fun y : ℝ => -y) (h' := -1)
      (g₁ := fun y : ℝ => B (x₀ + y * I)) (g₁' := M) (by simpa using hM) hneg (fun y hy => by simpa using hy)
    simpa [Function.comp_def] using this
  linarith

/-- The one-sided derivatives of a minimum: near `0` on one side `g` is one of two functions with the same value at `0`. -/
theorem deriv_min {f g : ℝ → ℝ} {f' g' : ℝ} {s : Set ℝ} (hf : HasDerivWithinAt f f' s 0) (hg : HasDerivWithinAt g g' s 0)
    (h0 : f 0 = g 0) (hs : ∀ y ∈ s, 0 < y) : HasDerivWithinAt (fun y => min (f y) (g y)) (min f' g') s 0 := by
  have e : (fun y => min (f y) (g y)) = fun y => (f y + g y - |f y - g y|) / 2 := by
    funext y; rcases le_total (f y) (g y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have e' : min f' g' = (f' + g' - |f' - g'|) / 2 := by
    rcases le_total f' g' with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [e, e']
  refine ((hf.add hg).sub ?_).div_const 2
  have hd := hf.sub hg
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd ⊢
  refine (hd.abs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' := hs y hy.1
  simp only [slope_def_field, Pi.sub_apply, sub_zero, h0, sub_self, abs_zero]
  rw [abs_div, abs_of_pos hy']

end XXZ.AnnalsGibbs.TBA.Original
