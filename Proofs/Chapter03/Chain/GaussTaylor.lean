import Gauss
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A uniform second-order expansion for the centered exponent. We apply
Convex.norm_image_sub_le_of_norm_hasDerivWithin_le twice on the same closed
ball, first to the derivative with its linear term removed, then to the
quadratic remainder. That estimate and AnalyticAt.deriv are from Mathlib
v4.36.0 (Apache-2.0). -/
noncomputable section
open Filter Metric Real
open scoped Topology
namespace XXZ.AnnalsGibbs.Original

variable {f : ℂ → ℂ} {v z ε : ℝ}

private theorem quadratic_remainder {x h : ℂ} (hε : 0 < ε)
    (hball : ∀ w ∈ closedBall x ‖h‖,
      AnalyticAt ℂ f w ∧ ‖deriv (deriv f) w - (v : ℂ)‖ ≤ ε) :
    ‖f (x + h) - f x - h * deriv f x - (v : ℂ) / 2 * h^2‖ ≤ ε * ‖h‖^2 := by
  let s := closedBall x ‖h‖
  let g (w : ℂ) := deriv f w - (v : ℂ) * w
  let r (w : ℂ) := f w - f x - (w - x) * deriv f x - (v : ℂ) / 2 * (w - x)^2
  have hs : Convex ℝ s := convex_closedBall _ _
  have hx : x ∈ s := mem_closedBall_self (norm_nonneg h)
  have hy : x + h ∈ s := by simp [s, mem_closedBall, dist_eq_norm]
  have hg (w : ℂ) (hw : w ∈ s) :
      HasDerivWithinAt g (deriv (deriv f) w - (v : ℂ)) s w := by
    have hg' := (hball w hw).1.deriv.differentiableAt.hasDerivAt
    have hg₀ := (hg'.sub ((hasDerivAt_id' w).const_mul (v : ℂ))).hasDerivWithinAt (s := s)
    rw [mul_one] at hg₀
    exact hg₀
  have hg_bound (w : ℂ) (hw : w ∈ s) : ‖g w - g x‖ ≤ ε * ‖h‖ := by
    refine (hs.norm_image_sub_le_of_norm_hasDerivWithin_le hg
      (fun y hy => (hball y hy).2) hx hw).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    simpa only [s, mem_closedBall, dist_eq_norm] using hw
  have hr (w : ℂ) (hw : w ∈ s) : HasDerivWithinAt r (g w - g x) s w := by
    have hw' := (hasDerivAt_id' w).sub_const x
    have hf := (hball w hw).1.differentiableAt.hasDerivAt
    have hr' := (((hf.sub_const (f x)).sub (hw'.mul_const (deriv f x))).sub
      ((hw'.mul hw').const_mul ((v : ℂ) / 2)))
    simp only [r, pow_two]
    convert hr'.hasDerivWithinAt using 1
    unfold g
    ring
  simpa [r, pow_two, mul_assoc] using
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le hr hg_bound hx hy

/-- The subtracted term centers the first derivative at the varying real x. -/
def fourierIncrement (f : ℂ → ℂ) (x θ : ℝ) : ℂ :=
  f ((x : ℂ) + Complex.I * θ) - f x - Complex.I * θ * deriv f x

/-- The second derivative is evaluated at the limiting point z, uniformly
for all nearby centers and all sufficiently short imaginary increments. -/
theorem fourier_taylor_uniform (ha : AnalyticAt ℂ f (z : ℂ))
    (h₂ : deriv (deriv f) (z : ℂ) = (v : ℂ)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x θ : ℝ, |x - z| ≤ δ → |θ| ≤ δ →
      ‖fourierIncrement f x θ + ((v * θ^2 / 2 : ℝ) : ℂ)‖ ≤ ε * θ^2 := by
  have hcont : Tendsto (deriv (deriv f)) (𝓝 (z : ℂ)) (𝓝 (v : ℂ)) := by
    rw [← h₂]
    exact ha.deriv.deriv.continuousAt
  have he : ∀ᶠ w in 𝓝 (z : ℂ),
      AnalyticAt ℂ f w ∧ ‖deriv (deriv f) w - (v : ℂ)‖ ≤ ε := by
    filter_upwards [ha.eventually_analyticAt, hcont.eventually (ball_mem_nhds _ hε)] with w hw h
    exact ⟨hw, by simpa only [dist_eq_norm] using h.le⟩
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r / 3, by positivity, fun x θ hx hθ => ?_⟩
  let h := Complex.I * (θ : ℂ)
  have hnorm : ‖h‖ = |θ| := by simp [h]
  have hball : ∀ w ∈ closedBall (x : ℂ) ‖h‖,
      AnalyticAt ℂ f w ∧ ‖deriv (deriv f) w - (v : ℂ)‖ ≤ ε := by
    intro w hw
    apply hsub
    rw [mem_closedBall, hnorm] at hw
    have hdist := dist_triangle w (x : ℂ) (z : ℂ)
    have hxz : dist (x : ℂ) (z : ℂ) = |x - z| := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hxz] at hdist
    linarith
  have hq := quadratic_remainder hε hball
  rw [hnorm, sq_abs] at hq
  have hpow : h^2 = -(θ : ℂ)^2 := by simp [h, mul_pow, Complex.I_sq]
  rw [hpow] at hq
  unfold fourierIncrement
  convert hq using 2
  unfold h
  push_cast
  ring

/-- Uniform exponential decay on the central arc. The coefficient may
be chosen as one quarter of the limiting second derivative. -/
theorem fourier_taylor_bound (ha : AnalyticAt ℂ f (z : ℂ))
    (h₂ : deriv (deriv f) (z : ℂ) = (v : ℂ)) (hv : 0 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x θ : ℝ, |x - z| ≤ δ → |θ| ≤ δ → ∀ n : ℕ,
      ‖Complex.exp ((n : ℂ) * fourierIncrement f x θ)‖ ≤ exp (-(v / 4) * n * θ^2) := by
  obtain ⟨δ, hδ, hb⟩ := fourier_taylor_uniform ha h₂ (show 0 < v / 4 by positivity)
  refine ⟨δ, hδ, fun x θ hx hθ n => ?_⟩
  have h := (Complex.re_le_norm _).trans (hb x θ hx hθ)
  rw [Complex.add_re, Complex.ofReal_re] at h
  rw [Complex.norm_exp, exp_le_exp, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  have hr : (fourierIncrement f x θ).re ≤ -(v / 4) * θ^2 := by linarith
  rw [mul_comm (-(v / 4)), mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)

/-- The rescaled exponent converges even when its center moves with n. -/
theorem fourier_taylor_exponent {X : ℕ → ℝ} (ha : AnalyticAt ℂ f (z : ℂ))
    (h₂ : deriv (deriv f) (z : ℂ) = (v : ℂ)) (hX : Tendsto X atTop (𝓝 z)) (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * fourierIncrement f (X n) (t / √(n : ℝ)))
      atTop (𝓝 ((-v * t^2 / 2 : ℝ) : ℂ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := fourier_taylor_uniform ha h₂ (show 0 < ε / (t^2 + 1) by positivity)
  have ht : Tendsto (fun n : ℕ => t / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0, hX.eventually (ball_mem_nhds _ hδ),
    ht.eventually (ball_mem_nhds _ hδ)] with n hn hx hθ
  let θ := t / √(n : ℝ)
  have h : ‖fourierIncrement f (X n) θ + ((v * θ^2 / 2 : ℝ) : ℂ)‖ ≤
      ε / (t^2 + 1) * θ^2 :=
    hb (X n) θ (by simpa only [Real.dist_eq] using hx.le)
      (by simpa only [θ, Real.dist_eq, sub_zero] using hθ.le)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsq : (n : ℝ) * θ^2 = t^2 := by
    unfold θ
    rw [div_pow, sq_sqrt hn'.le]
    field_simp
  have hp : (n : ℂ) * ((v * θ^2 / 2 : ℝ) : ℂ) = ((v * t^2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← hsq]
    congr 1
    ring
  rw [dist_eq_norm]
  change ‖(n : ℂ) * fourierIncrement f (X n) θ - _‖ < ε
  rw [show (n : ℂ) * fourierIncrement f (X n) θ - ((-v * t^2 / 2 : ℝ) : ℂ) =
      (n : ℂ) * (fourierIncrement f (X n) θ + ((v * θ^2 / 2 : ℝ) : ℂ)) by
    rw [mul_add, hp]
    push_cast
    ring]
  rw [norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h hn'.le).trans_lt ?_
  rw [mul_left_comm, hsq, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

/-- The local input to fourier_gaussian_limit. -/
theorem fourier_taylor_limit {X : ℕ → ℝ} (ha : AnalyticAt ℂ f (z : ℂ))
    (h₂ : deriv (deriv f) (z : ℂ) = (v : ℂ)) (hX : Tendsto X atTop (𝓝 z)) (t : ℝ) :
    Tendsto (fun n : ℕ => Complex.exp ((n : ℂ) * fourierIncrement f (X n) (t / √(n : ℝ))))
      atTop (𝓝 (exp (-v * t^2 / 2) : ℂ)) := by
  rw [Complex.ofReal_exp]
  exact (Complex.continuous_exp.tendsto _).comp (fourier_taylor_exponent ha h₂ hX t)

end XXZ.AnnalsGibbs.Original
