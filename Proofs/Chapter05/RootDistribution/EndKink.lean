import Original56.Kinks
import AnnalsGibbs.ClaudeTBAGapC18
import AnnalsGibbs.ClaudeTBAPsiD

/-!
The function G of (5.26) across its zero line, as a function with a kink (13_matching.tex:57-62).

* `harm_of_grad`: a function on a strip whose gradient is the conjugate of a holomorphic function is harmonic.
* `GP_harm`: G is harmonic for |y| < π/s; by (5.24) its gradient comes from ½(μ_0 - μ_s), which is holomorphic.
* `GZ_kink`: -G is continuous across the line y = π/s, harmonic on both sides, and its normal derivative has the jump -πW(x); so
  this line contributes -πW(x)dx to the Laplacian of -G.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Har

theorem seg_const {g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ uIcc a b, HasDerivAt g 0 x) : g b = g a := by
  have h1 := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun _ => (0:ℝ)) (C := 0)
    (fun x hx => (h x hx).hasDerivWithinAt) (fun x _ => by simp) left_mem_uIcc right_mem_uIcc
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1

theorem re_deriv_x {Φ : ℂ → ℂ} {D : ℂ} {x y : ℝ} (h : HasDerivAt Φ D (pt x y)) :
    HasDerivAt (fun x : ℝ => (Φ (pt x y)).re) D.re x := by
  have h1 : HasDerivAt (fun x : ℝ => Φ (pt x y)) ((1:ℂ) • D) x := 
    HasDerivAt.scomp (g₁ := Φ) (h := fun x : ℝ => pt x y) x h (pt_deriv_x x y)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1).congr_deriv ?_
  rw [one_smul]; rfl

theorem re_deriv_y {Φ : ℂ → ℂ} {D : ℂ} {x y : ℝ} (h : HasDerivAt Φ D (pt x y)) :
    HasDerivAt (fun y : ℝ => (Φ (pt x y)).re) (-D.im) y := by
  have h1 : HasDerivAt (fun y : ℝ => Φ (pt x y)) (Complex.I • D) y :=
    HasDerivAt.scomp (g₁ := Φ) (h := fun y : ℝ => pt x y) y h (pt_deriv_y x y)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h1).congr_deriv ?_
  rw [Complex.reCLM_apply, smul_eq_mul, Complex.I_mul_re]

theorem harm_of_grad {b : ℝ} {G : ℝ → ℝ → ℝ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {w | |w.im| < b})
    (hx : ∀ x y : ℝ, |y| < b → HasDerivAt (fun x => G x y) (F (pt x y)).re x)
    (hy : ∀ x y : ℝ, |y| < b → HasDerivAt (G x) (-(F (pt x y)).im) y) :
    HarmonicOnNhd (fun w : ℂ => G w.re w.im) {w | |w.im| < b} := by
  have hO : IsOpen {w : ℂ | |w.im| < b} := isOpen_lt (by fun_prop) continuous_const
  intro w hw
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hO w hw
  obtain ⟨Φ, hΦ⟩ := (hF.mono hB).isExactOn_ball
  have hre : ∀ v ∈ Metric.ball w ε, G v.re v.im = (Φ v).re + (G w.re w.im - (Φ w).re) := fun v hv => by
    have hv' : ‖v - w‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hv
    have p1 : ∀ x ∈ uIcc w.re v.re, pt x w.im ∈ Metric.ball w ε := fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ?_ hv'
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      refine Real.sqrt_le_sqrt (add_le_add (sq_le_sq.2 ?_) (sq_le_sq.2 ?_))
      · rw [Complex.sub_re, Complex.sub_re, pt_re]; exact abs_sub_left_of_mem_uIcc hx
      · rw [Complex.sub_im, pt_im, sub_self, abs_zero]; exact abs_nonneg _
    have p2 : ∀ y ∈ uIcc w.im v.im, pt v.re y ∈ Metric.ball w ε := fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ?_ hv'
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      refine Real.sqrt_le_sqrt (add_le_add (sq_le_sq.2 ?_) (sq_le_sq.2 ?_))
      · rw [Complex.sub_re, Complex.sub_re, pt_re]
      · rw [Complex.sub_im, Complex.sub_im, pt_im]; exact abs_sub_left_of_mem_uIcc hy
    have im : ∀ {x y : ℝ}, pt x y ∈ Metric.ball w ε → |y| < b := fun {x y} h => by
      have h2 : |(pt x y).im| < b := hB h
      rwa [pt_im] at h2
    have e1 : G v.re w.im - (Φ (pt v.re w.im)).re = G w.re w.im - (Φ (pt w.re w.im)).re :=
      seg_const (g := fun x => G x w.im - (Φ (pt x w.im)).re) fun x h =>
        ((hx x w.im (im (p1 x h))).sub (re_deriv_x (hΦ _ (p1 x h)))).congr_deriv (sub_self _)
    have e2 : G v.re v.im - (Φ (pt v.re v.im)).re = G v.re w.im - (Φ (pt v.re w.im)).re :=
      seg_const (g := fun y => G v.re y - (Φ (pt v.re y)).re) fun y h =>
        ((hy v.re y (im (p2 y h))).sub (re_deriv_y (hΦ _ (p2 y h)))).congr_deriv (sub_self _)
    rw [pt_eta] at e1 e2
    linarith
  have h1 : AnalyticAt ℂ Φ w := DifferentiableOn.analyticAt (fun v hv => (hΦ v hv).differentiableAt.differentiableWithinAt)
    (Metric.ball_mem_nhds w hε)
  refine (harmonicAt_congr_nhds ?_).1 (h1.harmonicAt_re.add (harmonicAt_const (G w.re w.im - (Φ w).re)))
  filter_upwards [Metric.ball_mem_nhds w hε] with v hv using (hre v hv).symm

/-- **G is harmonic in the open strip.** -/
theorem GP_harm {s : ℝ} (hs : 0 < s) {W : ℝ → ℝ} (hW : Integrable W) :
    HarmonicOnNhd (fun w : ℂ => GP s W w.re w.im) {w | |w.im| < π * (1/s)} := by
  have h1 := (tanh_holo hs hW).const_mul ((s/4 : ℝ) : ℂ)
  rw [div_eq_mul_one_div π s] at h1
  refine harm_of_grad h1 (fun x y hy => ?_) fun x y hy => ?_
  · refine (GP_x hs hy hW x).congr_deriv ?_
    rw [Complex.re_ofReal_mul]; rfl
  · refine (GP_y hs hy hW x).congr_deriv ?_
    rw [Complex.im_ofReal_mul]; rfl

/-! ### The zero line of G -/

section Zero
variable {s : ℝ} (hs : 0 < s) {W : ℝ → ℝ} (hW : Integrable W) {M : ℝ} (hM : ∀ u, |W u| ≤ M)
include hs hW hM

/-- |∂_yG| ≤ ½πM in the open strip. -/
theorem GP_deriv_le (x : ℝ) {y : ℝ} (hy : |y| < π * (1/s)) : |deriv (GP s W x) y| ≤ π/2 * M := by
  have hπ := Real.pi_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have key : ∀ c : ℝ, |c| < 1 → |∫ v : ℝ, KK c v * W (x - v/s)| ≤ M := by
    have pos : ∀ c : ℝ, 0 < c → c < 1 → |∫ v : ℝ, KK c v * W (x - v/s)| ≤ M := fun c h0 h1 => by
      have hi := KK_integrable h0 h1
      have h2 : ∫ v : ℝ, KK c v = c := by
        have h3 := fourier_KK h0 h1 0
        have h4 : ∫ w : ℝ, Complex.exp ((0:ℝ) * w * Complex.I) * (KK c w : ℂ) = ((∫ w : ℝ, KK c w : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp
        rw [h4] at h3
        have h5 := Complex.ofReal_injective h3
        rw [h5]; unfold Sh; exact ite_eq_left rfl
      calc |∫ v : ℝ, KK c v * W (x - v/s)| ≤ ∫ v : ℝ, |KK c v * W (x - v/s)| := abs_integral_le_integral_abs
        _ ≤ ∫ v : ℝ, KK c v * M := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.mul_const M) (ae_of_all _ fun v => ?_)
          beta_reduce
          rw [abs_mul, abs_of_pos (KK_pos h0 h1 v)]
          exact mul_le_mul_of_nonneg_left (hM _) (KK_pos h0 h1 v).le
        _ = c * M := by rw [integral_mul_const, h2]
        _ ≤ M := by nlinarith
    intro c hc
    obtain ⟨h1, h2⟩ := abs_lt.1 hc
    rcases lt_trichotomy c 0 with h | h | h
    · have h3 := pos (-c) (by linarith) (by linarith)
      simp only [Plane.KK_odd, neg_mul, integral_neg, abs_neg] at h3
      exact h3
    · subst h
      simp only [KK_zero', zero_mul, integral_zero, abs_zero]
      exact hM0
    · exact pos c h h2
  rw [(GP_kernel hs hy hW x).deriv, abs_neg, abs_mul, abs_of_pos (half_pos hπ)]
  refine mul_le_mul_of_nonneg_left (key _ ?_) (half_pos hπ).le
  rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hπ, div_lt_one hπ]
  calc s * |y| < s * (π * (1/s)) := by gcongr
    _ = π := by field_simp

/-- The normal derivative at the zero line from below. -/
theorem GP_left (hc : Continuous W) (x : ℝ) : Tendsto (deriv (GP s W x)) (𝓝[<] (π * (1/s))) (𝓝 (-(π/2 * W x))) := by
  have hπ := Real.pi_pos
  have hb : 0 < π * (1/s) := by positivity
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun v => W (x - v/s)) (hc.comp (by fun_prop)) M
    fun v => hM _
  have h2 : Tendsto (fun y : ℝ => s*y/π) (𝓝[<] (π * (1/s))) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun y : ℝ => s*y/π := by fun_prop
      have h4 := h3.tendsto (π * (1/s))
      rw [show s * (π * (1/s)) / π = 1 by field_simp] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have h5 : y < π * (1/s) := hy
      rw [mem_Iio, div_lt_one hπ]
      calc s * y < s * (π * (1/s)) := by gcongr
        _ = π := by field_simp
  have h3 := (KK_dirac f).comp h2
  have h4 : f 0 = W x := by change W (x - 0/s) = W x; rw [zero_div, sub_zero]
  rw [h4] at h3
  refine ((h3.const_mul (π/2)).neg).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show -(π * (1/s)) < π * (1/s) by linarith)] with y hy
  exact (GP_kernel hs (abs_lt.2 hy) hW x).deriv.symm

/-- -G near its zero line y = π/s, as a function of x + i(y - π/s). -/
def GZ (s : ℝ) (W : ℝ → ℝ) (w : ℂ) : ℝ := -GP s W w.re (π * (1/s) + w.im)

omit hW hM in
theorem GP_shift (x y : ℝ) : GP s W x (π * (1/s) + y) = GP s W x (y + -(π * (1/s))) := by
  rw [← GP_period hs.ne' W x (y + -(π * (1/s)))]; congr 1; ring

omit hM in
theorem GZ_harm : HarmonicOnNhd (GZ s W) {w | |w.im| < 2 * (π * (1/s)) ∧ w.im ≠ 0} := by
  have hc0 : 0 < π * (1/s) := by positivity
  rintro w ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := abs_lt.1 h1
  rcases lt_or_gt_of_ne h2 with h5 | h5
  · have e : GZ s W = fun w : ℂ => -GP s W w.re (w.im + π * (1/s)) := funext fun w => by unfold GZ; rw [add_comm]
    rw [e]
    exact (harm_height (GP_harm hs hW) _ w (show |w.im + π * (1/s)| < π * (1/s) from abs_lt.2 ⟨by linarith, by linarith⟩)).neg
  · have e : GZ s W = fun w : ℂ => -GP s W w.re (w.im + -(π * (1/s))) := funext fun w => by unfold GZ; rw [GP_shift hs]
    rw [e]
    exact (harm_height (GP_harm hs hW) _ w (show |w.im + -(π * (1/s))| < π * (1/s) from
      abs_lt.2 ⟨by linarith, by linarith⟩)).neg

omit hM in
theorem GP_diff (x : ℝ) {y : ℝ} (hy : |y| < π * (1/s)) : DifferentiableAt ℝ (GP s W x) y :=
  (GP_kernel hs hy hW x).differentiableAt

omit hM in
theorem GZ_low (x : ℝ) {y : ℝ} (h1 : -(2 * (π * (1/s))) < y) (h2 : y < 0) :
    dir (GZ s W) Complex.I (pt x y) = -deriv (GP s W x) (π * (1/s) + y) := by
  have k1 := dir_y (harm_analytic (GZ_harm hs hW)) (x := x) (y := y)
    ⟨by rw [pt_im]; exact abs_lt.2 ⟨h1, by linarith⟩, by rw [pt_im]; exact h2.ne⟩
  have k2 := ((GP_diff hs hW x (show |π * (1/s) + y| < π * (1/s) from
    abs_lt.2 ⟨by linarith, by linarith⟩)).hasDerivAt.comp_const_add (π * (1/s)) y).neg
  have e : (fun y : ℝ => GZ s W (pt x y)) = -fun y => GP s W x (π * (1/s) + y) := funext fun y => by
    unfold GZ; rw [pt_re, pt_im]; rfl
  rw [e] at k1
  exact k1.unique k2

omit hM in
theorem GZ_up (x : ℝ) {y : ℝ} (h1 : 0 < y) (h2 : y < 2 * (π * (1/s))) :
    dir (GZ s W) Complex.I (pt x y) = -deriv (GP s W x) (y + -(π * (1/s))) := by
  have k1 := dir_y (harm_analytic (GZ_harm hs hW)) (x := x) (y := y)
    ⟨by rw [pt_im]; exact abs_lt.2 ⟨by linarith, h2⟩, by rw [pt_im]; exact h1.ne'⟩
  have k2 := ((GP_diff hs hW x (show |y + -(π * (1/s))| < π * (1/s) from
    abs_lt.2 ⟨by linarith, by linarith⟩)).hasDerivAt.comp_add_const y (-(π * (1/s)))).neg
  have e : (fun y : ℝ => GZ s W (pt x y)) = -fun y => GP s W x (y + -(π * (1/s))) := funext fun y => by
    unfold GZ; rw [pt_re, pt_im, GP_shift hs]; rfl
  rw [e] at k1
  exact k1.unique k2

omit hs hW hM in
theorem GP_deriv_odd (x y : ℝ) : deriv (GP s W x) (-y) = -deriv (GP s W x) y := by
  have h1 := deriv_comp_neg (GP s W x) y
  rw [show (fun y => GP s W x (-y)) = GP s W x from funext fun y => GP_even s W x y] at h1
  linarith

theorem GZ_bdd {w : ℂ} (h : |w.im| < 2 * (π * (1/s))) (h0 : w.im ≠ 0) : |dir (GZ s W) Complex.I w| ≤ π/2 * M := by
  have hc0 : 0 < π * (1/s) := by have := Real.pi_pos; positivity
  obtain ⟨h4, h5⟩ := abs_lt.1 h
  rw [← pt_eta w]
  rcases lt_or_gt_of_ne h0 with h6 | h6
  · rw [GZ_low hs hW _ h4 h6, abs_neg]
    exact GP_deriv_le hs hW hM _ (abs_lt.2 ⟨by linarith, by linarith⟩)
  · rw [GZ_up hs hW _ h6 h5, abs_neg]
    exact GP_deriv_le hs hW hM _ (abs_lt.2 ⟨by linarith, by linarith⟩)

theorem GZ_lim_up (hc : Continuous W) (x : ℝ) :
    Tendsto (fun y => dir (GZ s W) Complex.I (pt x y)) (𝓝[>] 0) (𝓝 (-(π/2 * W x))) := by
  have hc0 : 0 < π * (1/s) := by have := Real.pi_pos; positivity
  have h1 : Tendsto (fun y : ℝ => π * (1/s) - y) (𝓝[>] 0) (𝓝[<] (π * (1/s))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (show Continuous fun y : ℝ => π * (1/s) - y by fun_prop).tendsto 0
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using sub_lt_self _ (show (0:ℝ) < y from hy)
  refine ((GP_left hs hW hM hc x).comp h1).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 2 * (π * (1/s)) by linarith)] with y hy
  rw [GZ_up hs hW x hy.1 hy.2, show y + -(π * (1/s)) = -(π * (1/s) - y) by ring, GP_deriv_odd, neg_neg]; rfl

theorem GZ_lim_low (hc : Continuous W) (x : ℝ) :
    Tendsto (fun y => dir (GZ s W) Complex.I (pt x y)) (𝓝[<] 0) (𝓝 (π/2 * W x)) := by
  have hc0 : 0 < π * (1/s) := by have := Real.pi_pos; positivity
  have h1 : Tendsto (fun y : ℝ => π * (1/s) + y) (𝓝[<] 0) (𝓝[<] (π * (1/s))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (show Continuous fun y : ℝ => π * (1/s) + y by fun_prop).tendsto 0
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using add_lt_of_neg_right _ (show y < (0:ℝ) from hy)
  have h2 := ((GP_left hs hW hM hc x).comp h1).neg
  rw [neg_neg] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show -(2 * (π * (1/s))) < 0 by linarith)] with y hy
  rw [GZ_low hs hW x hy.1 hy.2]; rfl

/-- **The zero line of G** (13_matching.tex:57-62).  -G is continuous for |y - π/s| < 2π/s, harmonic off the line y = π/s, and the
normal derivative has the jump -πW(x) there. -/
theorem GZ_kink (hc : Continuous W) : Kink (2 * (π * (1/s))) (GZ s W) fun x => -(W x / 2) := by
  have hc0 : 0 < 2 * (π * (1/s)) := by have := Real.pi_pos; positivity
  refine kink_of hc0 (GZ_harm hs hW) (fun R ρ hρ => ⟨π/2 * M, fun w _ h2 h3 => GZ_bdd hs hW hM (h2.trans_lt hρ) h3⟩) (fun x => ?_)
    ⟨fun x => -(π/2 * W x), fun x => π/2 * W x, GZ_lim_up hs hW hM hc, GZ_lim_low hs hW hM hc, fun x => by ring⟩
  have h1 : Continuous fun y : ℝ => GZ s W (pt x y) := by
    unfold GZ
    simp only [pt_re, pt_im]
    exact ((GP_cont hs hW hM x).comp (by fun_prop)).neg
  exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds

end Zero

#print axioms GP_harm
#print axioms GZ_kink

end XXZ.AnnalsGibbs.TBA.Original
