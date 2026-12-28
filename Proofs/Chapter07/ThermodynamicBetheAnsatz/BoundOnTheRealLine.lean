import AnnalsGibbs.ClaudeTBAStrip
import AnnalsGibbs.ClaudeTBAWalk

/-!
The kernels on the line.  a_y(x) = y / (π (x² + y²)) and s_t(x) = sech(π x/2t)/4t.
For y > t the shift formula gives a_y = s_t * (a_{y-t} + a_{y+t}).  At y = t the
lower term becomes a unit mass, a_t = s_t + s_t * a_{2t}, by letting y decrease to t.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

/-- The real part of the shift formula. -/
theorem strip_shift_re {t : ℝ} {G : ℂ → ℂ} {M : ℝ} (ht : 0 < t)
    (hc : ContinuousOn G {w | |w.im| ≤ t}) (hd : DifferentiableOn ℂ G {w | |w.im| < t})
    (hb : ∀ w, |w.im| ≤ t → ‖G w‖ ≤ M) (x : ℝ) :
    ∫ u : ℝ, sLine t (x - u) * ((G (u + t * Complex.I)).re + (G (u - t * Complex.I)).re) =
      (G x).re := by
  have ip := integrable_edge ht hc hb x 1 (Or.inl rfl)
  have im := integrable_edge ht hc hb x (-1) (Or.inr rfl)
  have hi : Integrable fun u : ℝ => (sLine t (x - u) : ℂ) *
      (G (u + t * Complex.I) + G (u - t * Complex.I)) := by
    refine (ip.add im).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply]
    push_cast
    ring_nf
  have h := congrArg Complex.re (strip_shift ht hc hd hb x)
  rw [← h]
  refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm hi)
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.add_re]

/-- The Poisson kernel of the half plane at height y. -/
def aLine (y x : ℝ) : ℝ := y / (π * (x ^ 2 + y ^ 2))

theorem aLine_pos {y : ℝ} (hy : 0 < y) (x : ℝ) : 0 < aLine y x := by unfold aLine; positivity

theorem aLine_neg (y x : ℝ) : aLine y (-x) = aLine y x := by unfold aLine; rw [neg_sq]

theorem continuous_aLine {y : ℝ} (hy : 0 < y) : Continuous (aLine y) := by
  have h : ∀ x : ℝ, π * (x ^ 2 + y ^ 2) ≠ 0 := fun x => by positivity
  have hc : Continuous fun x : ℝ => π * (x ^ 2 + y ^ 2) := by fun_prop
  exact continuous_const.div hc h

/-- Continuity in the height, from above. -/
theorem tendsto_aLine_height {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Tendsto (fun ε : ℝ => aLine (y + ε) x) (𝓝[>] 0) (𝓝 (aLine y x)) := by
  have h0 : Continuous fun ε : ℝ => y + ε := by fun_prop
  have h1 : Tendsto (fun ε : ℝ => y + ε) (𝓝 0) (𝓝 y) := by simpa using h0.tendsto 0
  have h2 : Tendsto (fun ε : ℝ => π * (x ^ 2 + (y + ε) ^ 2)) (𝓝 0) (𝓝 (π * (x ^ 2 + y ^ 2))) :=
    ((h1.pow 2).const_add _).const_mul _
  have h3 : π * (x ^ 2 + y ^ 2) ≠ 0 := by positivity
  exact (h1.div h2 h3).mono_left nhdsWithin_le_nhds

theorem aLine_le {y : ℝ} (hy : 0 < y) (x : ℝ) : aLine y x ≤ 1 / (π * y) := by
  unfold aLine
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg x)]

theorem aLine_one (v : ℝ) : aLine 1 v = π⁻¹ * (1 + v ^ 2)⁻¹ := by
  unfold aLine
  rw [one_pow, add_comm (v^2), one_div, mul_inv]

theorem integrable_aLine_one : Integrable (aLine 1) := by
  have : aLine 1 = fun v => π⁻¹ * (1 + v ^ 2)⁻¹ := funext aLine_one
  rw [this]
  exact integrable_inv_one_add_sq.const_mul _

theorem integral_aLine_one : ∫ v, aLine 1 v = 1 := by
  simp only [aLine_one]
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  exact inv_mul_cancel₀ Real.pi_pos.ne'

theorem aLine_scale {y : ℝ} (hy : 0 < y) (v : ℝ) : aLine y (y * v) = y⁻¹ * aLine 1 v := by
  unfold aLine
  field_simp

theorem integrable_aLine {y : ℝ} (hy : 0 < y) : Integrable (aLine y) := by
  have h := (integrable_aLine_one.const_mul y⁻¹).comp_mul_left' (R := y⁻¹) (inv_ne_zero hy.ne')
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← aLine_scale hy, mul_inv_cancel_left₀ hy.ne']

theorem integral_aLine {y : ℝ} (hy : 0 < y) : ∫ x, aLine y x = 1 := by
  have h := Measure.integral_comp_mul_left (aLine y) y
  simp only [aLine_scale hy] at h
  rw [integral_const_mul, integral_aLine_one, mul_one, abs_of_pos (inv_pos.2 hy), smul_eq_mul] at h
  have := mul_left_cancel₀ (inv_ne_zero hy.ne') (h.symm.trans (mul_one y⁻¹).symm)
  exact this

/-- F_y(w) = 1 / (π (y - i w)). -/
def cauchyT (y : ℝ) (w : ℂ) : ℂ := (π * (y - Complex.I * w))⁻¹

theorem cauchyT_re (y x : ℝ) : (cauchyT y x).re = aLine y x := by
  unfold cauchyT aLine
  have : (π * (y - Complex.I * x) : ℂ) = ⟨π * y, -(π * x)⟩ := by
    apply Complex.ext <;> simp
  rw [this, Complex.inv_re, Complex.normSq_mk]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hp := Real.pi_pos
    have h1 : π * (x ^ 2 + y ^ 2) ≠ 0 := by positivity
    have h2 : π * y * (π * y) + -(π * x) * -(π * x) ≠ 0 := by
      have : π * y * (π * y) + -(π * x) * -(π * x) = π ^ 2 * (x ^ 2 + y ^ 2) := by ring
      rw [this]; positivity
    rw [div_eq_div_iff h2 h1]
    ring

theorem cauchyT_shift (y η u : ℝ) : cauchyT y (u + η * Complex.I) = cauchyT (y + η) u := by
  unfold cauchyT
  congr 2
  push_cast
  linear_combination (-(η:ℂ)) * Complex.I_mul_I

theorem den_re (y : ℝ) (w : ℂ) : ((y:ℂ) - Complex.I * w).re = y + w.im := by simp

theorem cauchyT_bound {y t : ℝ} (hy : t < y) {w : ℂ} (hw : |w.im| ≤ t) :
    ‖cauchyT y w‖ ≤ (π * (y - t))⁻¹ := by
  have h1 : y - t ≤ ‖(y:ℂ) - Complex.I * w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [den_re]
    linarith [neg_le_of_abs_le hw]
  unfold cauchyT
  rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have : 0 < y - t := sub_pos.2 hy
  gcongr

theorem cauchyT_differentiableAt {y t : ℝ} (hy : t < y) {w : ℂ} (hw : |w.im| ≤ t) :
    DifferentiableAt ℂ (cauchyT y) w := by
  unfold cauchyT
  refine DifferentiableAt.inv (by fun_prop) (mul_ne_zero (by exact_mod_cast Real.pi_pos.ne') ?_)
  intro h
  have := congrArg Complex.re h
  rw [den_re, Complex.zero_re] at this
  linarith [neg_le_of_abs_le hw]

/-- a_y = s_t * (a_{y+t} + a_{y-t}) for y > t. -/
theorem aLine_shift {y t : ℝ} (ht : 0 < t) (hy : t < y) (x : ℝ) :
    ∫ u, sLine t (x - u) * (aLine (y + t) u + aLine (y - t) u) = aLine y x := by
  have h := strip_shift_re (G := cauchyT y) ht
    (fun w hw => (cauchyT_differentiableAt hy hw).continuousAt.continuousWithinAt)
    (fun w hw => (cauchyT_differentiableAt hy (le_of_lt hw)).differentiableWithinAt)
    (fun w hw => cauchyT_bound hy hw) x
  rw [cauchyT_re] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h1 := cauchyT_shift y t u
  have h2 := cauchyT_shift y (-t) u
  simp only
  rw [h1, show (u:ℂ) - t * Complex.I = u + ((-t : ℝ):ℂ) * Complex.I by push_cast; ring, h2,
    cauchyT_re, cauchyT_re, ← sub_eq_add_neg]

/-- a_ε is an approximate identity as ε ↓ 0. -/
theorem tendsto_aLine_conv {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ v, |f v| ≤ M) (x : ℝ) :
    Tendsto (fun ε => ∫ u, f (x - u) * aLine ε u) (𝓝[>] 0) (𝓝 (f x)) := by
  have he : ∀ ε ∈ Ioi (0:ℝ), ∫ u, f (x - u) * aLine ε u = ∫ v, f (x - ε * v) * aLine 1 v := by
    intro ε hε
    have hε' : (0:ℝ) < ε := hε
    have h := Measure.integral_comp_mul_left (fun u => f (x - u) * aLine ε u) ε
    simp only [aLine_scale hε'] at h
    rw [abs_of_pos (inv_pos.2 hε'), smul_eq_mul] at h
    have h2 : ∫ v, f (x - ε * v) * (ε⁻¹ * aLine 1 v) = ε⁻¹ * ∫ v, f (x - ε * v) * aLine 1 v := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun v => by ring)
    rw [h2] at h
    exact (mul_left_cancel₀ (inv_ne_zero hε'.ne') h).symm
  refine Tendsto.congr' (f₁ := fun ε => ∫ v, f (x - ε * v) * aLine 1 v) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε using (he ε hε).symm
  have hl : f x = ∫ v, f x * aLine 1 v := by rw [integral_const_mul, integral_aLine_one, mul_one]
  rw [hl]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => M * aLine 1 v)
    (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => Eventually.of_forall fun v => ?_)
    (integrable_aLine_one.const_mul M) (Eventually.of_forall fun v => ?_)
  · exact ((hf.comp (by fun_prop)).mul (continuous_aLine one_pos)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (aLine_pos one_pos v).le]
    exact mul_le_mul_of_nonneg_right (hM _) (aLine_pos one_pos v).le
  · have : Tendsto (fun ε : ℝ => f (x - ε * v)) (𝓝 0) (𝓝 (f x)) := by
      have hc : Continuous fun ε : ℝ => f (x - ε * v) := hf.comp (by fun_prop)
      simpa using hc.tendsto 0
    exact (this.mono_left nhdsWithin_le_nhds).mul_const _

/-- a_t = s_t + s_t * a_{2t}. -/
theorem aLine_first {t : ℝ} (ht : 0 < t) (x : ℝ) :
    aLine t x = sLine t x + ∫ u, sLine t (x - u) * aLine (2*t) u := by
  have hs : ∀ v, |sLine t v| ≤ 1 / (4*t) := fun v => by
    rw [abs_of_pos (sLine_pos ht v)]; exact sLine_le ht v
  have isx : Integrable fun u => sLine t (x - u) := (integrable_sLine ht).comp_sub_left x
  have h1 := tendsto_aLine_height ht x
  have h2 := tendsto_aLine_conv (continuous_sLine t) hs x
  have h3 : Tendsto (fun ε => ∫ u, sLine t (x - u) * aLine (2*t + ε) u) (𝓝[>] 0)
      (𝓝 (∫ u, sLine t (x - u) * aLine (2*t) u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => sLine t (x - u) * (1 / (π * (2*t)))) ?_ ?_ (isx.mul_const _)
      (Eventually.of_forall fun u => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have : (0:ℝ) < ε := hε
      exact (((continuous_sLine t).comp (by fun_prop)).mul
        (continuous_aLine (by positivity))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0:ℝ) < ε := hε
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul, Real.norm_of_nonneg (sLine_pos ht _).le,
        Real.norm_of_nonneg (aLine_pos (by positivity) u).le]
      refine mul_le_mul_of_nonneg_left ((aLine_le (by positivity) u).trans ?_) (sLine_pos ht _).le
      gcongr
      linarith
    · exact (tendsto_aLine_height (by positivity) u).const_mul _
  refine tendsto_nhds_unique h1 ((h2.add h3).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0:ℝ) < ε := hε
  have h := aLine_shift ht (show t < t + ε by linarith) x
  rw [show t + ε + t = 2*t + ε by ring, show t + ε - t = ε by ring] at h
  rw [← h, ← integral_add]
  · exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  · exact isx.mul_bdd (c := 1 / (π * ε)) (continuous_aLine hε').aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (aLine_pos hε' u).le]; exact aLine_le hε' u)
  · have hp : 0 < 2*t + ε := by positivity
    exact isx.mul_bdd (c := 1 / (π * (2*t + ε))) (continuous_aLine hp).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (aLine_pos hp u).le]; exact aLine_le hp u)

/-- s_t as a half kernel on the line. -/
def lineHalf (t : ℝ) (ht : 0 < t) : HalfKernel ℝ volume where
  s := sLine t
  cont := continuous_sLine t
  pos := sLine_pos ht
  even := sLine_neg t
  int := integrable_sLine ht
  half := integral_sLine ht
  dom := by
    refine ⟨fun u => Real.exp (π / (2*t)) * sLine t u, (integrable_sLine ht).const_mul _, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with δ hδ u
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hδ
    refine (sLine_shift ht u δ).trans (mul_le_mul_of_nonneg_right ?_ (sLine_pos ht u).le)
    refine Real.exp_le_exp.2 ?_
    have : 0 < π / (2*t) := by positivity
    nlinarith

theorem lineHalf_cv {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    (lineHalf t ht).cv f x = ∫ u, sLine t (x - u) * f u := (lineHalf t ht).cv_swap f x

#print axioms strip_shift_re
#print axioms aLine_shift
#print axioms aLine_first
#print axioms lineHalf
#print axioms integral_aLine
end XXZ.AnnalsGibbs.TBA
end
