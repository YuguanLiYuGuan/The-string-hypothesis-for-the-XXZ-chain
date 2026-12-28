import AnnalsGibbs.ClaudeTBACauchy
import Mathlib.Analysis.Complex.Schwarz

/-!
Continuation across an edge of the strip.  If f is bounded on the line and extends to a bounded
holomorphic function F in a strip |Im w| < ε, then s * f, holomorphic for |Im w| < t, extends to
|Im w| < t + η for some η > 0, and the extension U satisfies U(v+it) + U(v-it) = F(v) near the line.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Smooth

variable {t r ε : ℝ}

/-- Holomorphic and bounded in the strip |Im w| < r. -/
structure SH (r : ℝ) (G : ℂ → ℂ) : Prop where
  diff : ∀ w : ℂ, |w.im| < r → DifferentiableAt ℂ G w
  bdd : ∃ M, 0 ≤ M ∧ ∀ w : ℂ, |w.im| < r → ‖G w‖ ≤ M

namespace SH
variable {G G' : ℂ → ℂ}

theorem mono (h : SH r G) (hε : ε ≤ r) : SH ε G := by
  obtain ⟨M, h0, hM⟩ := h.bdd
  exact ⟨fun w hw => h.diff w (hw.trans_le hε), M, h0, fun w hw => hM w (hw.trans_le hε)⟩

theorem add (h : SH r G) (h' : SH r G') : SH r fun w => G w + G' w := by
  obtain ⟨M, h0, hM⟩ := h.bdd
  obtain ⟨M', h0', hM'⟩ := h'.bdd
  exact ⟨fun w hw => (h.diff w hw).add (h'.diff w hw), M + M', by positivity,
    fun w hw => (norm_add_le _ _).trans (add_le_add (hM w hw) (hM' w hw))⟩

theorem mul (h : SH r G) (h' : SH r G') : SH r fun w => G w * G' w := by
  obtain ⟨M, h0, hM⟩ := h.bdd
  obtain ⟨M', h0', hM'⟩ := h'.bdd
  exact ⟨fun w hw => (h.diff w hw).mul (h'.diff w hw), M * M', by positivity,
    fun w hw => by rw [norm_mul]; exact mul_le_mul (hM w hw) (hM' w hw) (norm_nonneg _) h0⟩

theorem const (c : ℂ) : SH r fun _ => c :=
  ⟨fun _ _ => differentiableAt_const c, ‖c‖, norm_nonneg _, fun _ _ => le_rfl⟩

/-- A bounded holomorphic function that is real on the line has small imaginary part near the line. -/
theorem im_small (h : SH r G) (hr : 0 < r) (h0 : ∀ x : ℝ, (G x).im = 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε, 0 < ε ∧ ε ≤ r ∧ ∀ w : ℂ, |w.im| < ε → |(G w).im| < η := by
  obtain ⟨M, hM0, hM⟩ := h.bdd
  have hK : 0 < 2 * M + 1 := by linarith
  refine ⟨min r (η * r / (2 * M + 1)), lt_min hr (by positivity), min_le_left _ _, fun w hw => ?_⟩
  have h1 : |w.im| < r := hw.trans_le (min_le_left _ _)
  have h2 : |w.im| < η * r / (2 * M + 1) := hw.trans_le (min_le_right _ _)
  have hb : ∀ v ∈ ball (w.re : ℂ) r, |v.im| < r := fun v hv => by
    have := (Complex.abs_im_le_norm (v - w.re)).trans_lt (mem_ball_iff_norm.1 hv)
    simpa using this
  have hd : dist w w.re = |w.im| := by
    have e : w - w.re = w.im * I := by
      apply Complex.ext <;> simp
    rw [Complex.dist_eq, e, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := G) (c := (w.re : ℂ)) (z := w) (R₁ := r) (R₂ := 2 * M + 1)
    (fun v hv => (h.diff v (hb v hv)).differentiableWithinAt)
    (fun v hv => by
      rw [mem_closedBall_iff_norm]
      have a := hM v (hb v hv)
      have b := hM w.re (by simpa using hr)
      linarith [norm_sub_le (G v) (G w.re)])
    (by rw [mem_ball, hd]; exact h1)
  rw [hd] at h3
  have h4 : |(G w).im| ≤ dist (G w) (G w.re) := by
    have := Complex.abs_im_le_norm (G w - G w.re)
    rwa [Complex.sub_im, h0, sub_zero, ← Complex.dist_eq] at this
  refine h4.trans_lt (h3.trans_lt ?_)
  rw [lt_div_iff₀ hK] at h2
  rw [div_mul_eq_mul_div, div_lt_iff₀ hr]
  linarith

/-- For G real on the line: log(1 + e^G) and 1/(1 + e^{-G}) are bounded and holomorphic near the line. -/
theorem soft_fill (h : SH r G) (hr : 0 < r) (h0 : ∀ x : ℝ, (G x).im = 0) :
    ∃ ε, 0 < ε ∧ ε ≤ r ∧ SH ε (fun w => Complex.log (1 + cexp (G w))) ∧ SH ε (fun w => cexp (G w) / (1 + cexp (G w))) ∧
      ∀ w : ℂ, |w.im| < ε → 1 + cexp (G w) ≠ 0 := by
  obtain ⟨M, hM0, hM⟩ := h.bdd
  obtain ⟨ε, h1, h2, h3⟩ := h.im_small hr h0 one_pos
  have key : ∀ w : ℂ, |w.im| < ε → 1 ≤ (1 + cexp (G w)).re := fun w hw => by
    have a := abs_lt.1 (h3 w hw)
    have hpi := Real.two_le_pi
    have b : 0 < Real.cos (G w).im := Real.cos_pos_of_mem_Ioo ⟨by linarith [a.1], by linarith [a.2]⟩
    rw [Complex.add_re, Complex.one_re, Complex.exp_re]
    have := mul_pos (Real.exp_pos (G w).re) b
    linarith
  have hs : ∀ w : ℂ, |w.im| < ε → 1 + cexp (G w) ∈ slitPlane := fun w hw => Or.inl (by linarith [key w hw])
  have hn : ∀ w : ℂ, |w.im| < ε → 1 ≤ ‖1 + cexp (G w)‖ := fun w hw =>
    (key w hw).trans (Complex.re_le_norm _)
  have hu : ∀ w : ℂ, |w.im| < ε → ‖cexp (G w)‖ ≤ Real.exp M := fun w hw => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hM w (hw.trans_le h2)))
  have hd : ∀ w : ℂ, |w.im| < ε → DifferentiableAt ℂ (fun w => 1 + cexp (G w)) w := fun w hw =>
    (h.diff w (hw.trans_le h2)).cexp.const_add 1
  refine ⟨ε, h1, h2, ⟨fun w hw => (hd w hw).clog (hs w hw), Real.log (1 + Real.exp M) + π, ?_, fun w hw => ?_⟩,
    ⟨fun w hw => (h.diff w (hw.trans_le h2)).cexp.div (hd w hw) (Complex.slitPlane_ne_zero (hs w hw)), Real.exp M,
      (Real.exp_pos _).le, fun w hw => ?_⟩, fun w hw => Complex.slitPlane_ne_zero (hs w hw)⟩
  · have := Real.log_nonneg (show (1:ℝ) ≤ 1 + Real.exp M by linarith [Real.exp_pos M])
    have := Real.pi_pos
    positivity
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi _))
    rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg (hn w hw))]
    refine Real.log_le_log (by linarith [hn w hw]) ((norm_add_le _ _).trans ?_)
    rw [norm_one]; linarith [hu w hw]
  · rw [norm_div]
    exact (div_le_self (norm_nonneg _) (hn w hw)).trans (hu w hw)

end SH

/-- A function holomorphic in a strip whose zeros on the line accumulate at a real point vanishes in the strip. -/
theorem strip_zero {G : ℂ → ℂ} (hG : ∀ w : ℂ, |w.im| < r → DifferentiableAt ℂ G w) {x₀ : ℝ}
    (h0 : ∃ᶠ x : ℝ in 𝓝[≠] x₀, G x = 0) {w : ℂ} (hw : |w.im| < r) : G w = 0 := by
  have hr : 0 < r := (abs_nonneg _).trans_lt hw
  have ho : IsOpen {w : ℂ | |w.im| < r} := strip_open r
  have ha : AnalyticOnNhd ℂ G {w : ℂ | |w.im| < r} := fun v hv =>
    DifferentiableOn.analyticAt (fun u hu => (hG u hu).differentiableWithinAt) (ho.mem_nhds hv)
  have hf : ∃ᶠ v in 𝓝[≠] (x₀ : ℂ), G v = 0 := by
    have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto x₀).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx h
      exact hx (Complex.ofReal_injective h)
    exact hT.frequently h0
  exact ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (strip_convex r).isPreconnected (real_mem hr x₀) hf hw

theorem ext_SH (ht : 0 < t) (h0 : 0 ≤ r) (hr : r < t) {f : ℝ → ℝ} (hf : BM f) : SH r (ext t f) := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hπ := Real.pi_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 : (0:ℝ) ≤ r/π := by positivity
  have h2 : r/π < t/π := div_lt_div_of_pos_right hr hπ
  have h3 := Plane.cos_angle_pos h1 h2
  obtain ⟨K, hK⟩ : ∃ K, K = 1 / (4 * π * (t/π) * Real.cos (π * (r/π) / (2*(t/π)))) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hS := integrable_sech (width ht)
  have hS0 : 0 ≤ ∫ u, sech (1/(2*(t/π))) u := integral_nonneg fun u => (sech_pos (1/(2*(t/π))) u).le
  refine ⟨fun w hw => ext_diff ht hf (hw.trans hr), 2 * (K * M * ∫ u, sech (1/(2*(t/π))) u), by positivity,
    fun w hw => ?_⟩
  unfold ext
  rw [norm_mul, show ‖(2:ℂ)‖ = 2 by simp]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  rw [← integral_const_mul, ← integral_sub_left_eq_self (fun u => K * M * sech (1/(2*(t/π))) u) volume w.re]
  refine norm_integral_le_of_norm_le ((hS.const_mul _).comp_sub_left w.re) (Eventually.of_forall fun u => ?_)
  have h4 : |(w - u).im| ≤ π * (r/π) := by rw [show π * (r/π) = r by field_simp]; simpa using hw.le
  have h5 := Plane.sC_norm h1 h2 h4
  have h6 : (w - u).re = w.re - u := by simp
  rw [h6, ← hK] at h5
  rw [norm_mul, norm_real]
  calc _ ≤ (K * (Real.cosh (1/(2*(t/π)) * (w.re - u)))⁻¹) * M := mul_le_mul h5 (hM u) (norm_nonneg _) (by positivity)
    _ = _ := by unfold sech; ring

/-- s * f written with the line of integration at height θ: ∫ s(w - u - iθ) F(u + iθ) du. -/
def shiftE (t θ : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (ext t (fun u => (F (u + θ * I)).re) (w - θ * I) + I * ext t (fun u => (F (u + θ * I)).im) (w - θ * I)) / 2

section Shift
variable {F : ℂ → ℂ} {f : ℝ → ℝ} {θ : ℝ}

theorem line_bm (hF : SH ε F) (hθ : |θ| < ε) :
    BM (fun u : ℝ => (F (u + θ * I)).re) ∧ BM (fun u : ℝ => (F (u + θ * I)).im) := by
  obtain ⟨M, -, hM⟩ := hF.bdd
  have hm : ∀ u : ℝ, |((u:ℂ) + θ * I).im| < ε := fun u => by simpa using hθ
  have hc : Continuous fun u : ℝ => F (u + θ * I) := continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (f := fun u : ℝ => (u:ℂ) + θ * I) (hF.diff _ (hm u)).continuousAt (by fun_prop)
  exact ⟨⟨(Complex.continuous_re.comp hc).measurable, M, fun u => (Complex.abs_re_le_norm _).trans (hM _ (hm u))⟩,
    ⟨(Complex.continuous_im.comp hc).measurable, M, fun u => (Complex.abs_im_le_norm _).trans (hM _ (hm u))⟩⟩

theorem shiftE_diff (ht : 0 < t) (hF : SH ε F) (hθ : |θ| < ε) {w : ℂ} (hw : |w.im - θ| < t) :
    DifferentiableAt ℂ (shiftE t θ F) w := by
  obtain ⟨h1, h2⟩ := line_bm hF hθ
  have h3 : |(w - θ * I).im| < t := by simpa using hw
  have hs : DifferentiableAt ℂ (fun w : ℂ => w - θ * I) w := by fun_prop
  have a1 := DifferentiableAt.comp (f := fun w : ℂ => w - θ * I) w (ext_diff ht h1 h3) hs
  have a2 := DifferentiableAt.comp (f := fun w : ℂ => w - θ * I) w (ext_diff ht h2 h3) hs
  exact (a1.add (a2.const_mul I)).div_const 2

theorem shiftE_int (ht : 0 < t) (hF : SH ε F) (hθ : |θ| < ε) {w : ℂ} (hw : |w.im - θ| < t) :
    shiftE t θ F w = ∫ u : ℝ, Plane.sC (t/π) (w - (u + θ * I)) * F (u + θ * I) := by
  obtain ⟨h1, h2⟩ := line_bm hF hθ
  have h3 : |(w - θ * I).im| < t := by simpa using hw
  have i1 := ext_int ht h1 h3
  have i2 := ext_int ht h2 h3
  unfold shiftE ext
  rw [show ∀ a b : ℂ, (2 * a + I * (2 * b)) / 2 = a + I * b from fun a b => by ring, ← integral_const_mul,
    ← integral_add i1 (i2.const_mul I)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change Plane.sC (t/π) (w - θ * I - u) * (F (u + θ * I)).re + I * (Plane.sC (t/π) (w - θ * I - u) * (F (u + θ * I)).im) =
    Plane.sC (t/π) (w - (u + θ * I)) * F (u + θ * I)
  conv_rhs => rw [← Complex.re_add_im (F (u + θ * I))]
  rw [show w - θ * I - u = w - (u + θ * I) by ring]
  ring

theorem shiftE_eq (ht : 0 < t) (hf : BM f) (hF : SH ε F) (hFf : ∀ x : ℝ, F x = f x) (hθ : |θ| < ε) {w : ℂ}
    (hw : |w.im| + |θ| < t) : shiftE t θ F w = ext t f w / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨M, hM0, hM⟩ := hF.bdd
  have h1 : |w.im - θ| < t := (abs_sub _ _).trans_lt hw
  rw [shiftE_int ht hF hθ h1]
  have im_le : ∀ ξ : ℂ, |ξ.im| ≤ |θ| → |(w - ξ.im * I).im| ≤ |w.im| + |θ| := fun ξ hξ => by
    have e : (w - ξ.im * I).im = w.im - ξ.im := by simp
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  have esp : ∀ ξ : ℂ, w - ξ = (w - ξ.im * I) - ξ.re := fun ξ => by
    conv_lhs => rw [← Complex.re_add_im ξ]
    ring
  have h := Plane.line_shift (F := fun ξ => Plane.sC (t/π) (w - ξ) * F ξ) (b := θ)
    (C := 1 / (4 * π * (t/π) * Real.cos (π * ((|w.im| + |θ|)/π) / (2*(t/π)))) * Real.exp (1 / (2 * (t/π)) * |w.re|) * M)
    (c := 1 / (2 * (t/π))) (width ht) (fun ξ hξ => ?_) (fun ξ hξ => ?_)
  · refine h.trans ?_
    unfold ext
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change Plane.sC (t/π) (w - u) * F u = Plane.sC (t/π) (w - u) * f u
    rw [hFf]
  · have a1 : (0:ℝ) ≤ (|w.im| + |θ|)/π := by positivity
    have a2 : (|w.im| + |θ|)/π < t/π := div_lt_div_of_pos_right hw hπ
    have a3 := Plane.differentiableAt_sC a1 a2 (w := w - ξ) (by
      rw [show π * ((|w.im| + |θ|)/π) = |w.im| + |θ| by field_simp]
      have := im_le ξ hξ
      simpa using this)
    have a4 : DifferentiableAt ℂ (fun ξ : ℂ => w - ξ) ξ := by fun_prop
    exact (DifferentiableAt.comp (g := Plane.sC (t/π)) (f := fun ξ : ℂ => w - ξ) ξ a3 a4).mul
      (hF.diff ξ (hξ.trans_lt hθ))
  · have b1 := sC_bound ht (r := |w.im| + |θ|) (by positivity) hw (im_le ξ hξ) (R := |w.re|) (by simp) ξ.re
    rw [← esp] at b1
    rw [norm_mul]
    refine (mul_le_mul b1 (hM ξ (hξ.trans_lt hθ)) (norm_nonneg _) ((norm_nonneg _).trans b1)).trans (le_of_eq ?_)
    unfold sech; ring

end Shift

/-- The two representations agree where both are defined. -/
theorem shiftE_agree (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {F : ℂ → ℂ} (hF : SH ε F) (hFf : ∀ x : ℝ, F x = f x)
    {θ : ℝ} (h1 : |θ| < ε) (h2 : |θ| < t) {w : ℂ} (hw : |w.im| < t) (hw' : |w.im - θ| < t) :
    shiftE t θ F w = ext t f w / 2 := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ, S = {w : ℂ | |w.im| < t} ∩ {w : ℂ | |w.im - θ| < t} := ⟨_, rfl⟩
  have ho : IsOpen S := by
    rw [hS]; exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  have hc : Convex ℝ S := by
    have e : S = Complex.imCLM ⁻¹' (Ioo (-t) t ∩ Ioo (θ - t) (θ + t)) := by
      rw [hS]; ext w
      change |w.im| < t ∧ |w.im - θ| < t ↔ (-t < w.im ∧ w.im < t) ∧ (θ - t < w.im ∧ w.im < θ + t)
      rw [abs_lt, abs_lt]
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, by linarith [b.1], by linarith [b.2]⟩
      · rintro ⟨a, b⟩; exact ⟨a, by linarith [b.1], by linarith [b.2]⟩
    rw [e]
    exact ((convex_Ioo _ _).inter (convex_Ioo _ _)).is_linear_preimage Complex.imCLM.isLinear
  have m0 : (0:ℂ) ∈ S := by
    rw [hS]; exact ⟨by simpa using ht, by simpa using h2⟩
  have a1 : AnalyticOnNhd ℂ (shiftE t θ F) S := fun v hv => by
    refine DifferentiableOn.analyticAt (s := S) (fun u hu => ?_) (ho.mem_nhds hv)
    rw [hS] at hu
    exact (shiftE_diff ht hF h1 hu.2).differentiableWithinAt
  have a2 : AnalyticOnNhd ℂ (fun w => ext t f w / 2) S := fun v hv => by
    refine DifferentiableOn.analyticAt (s := S) (fun u hu => ?_) (ho.mem_nhds hv)
    rw [hS] at hu
    exact ((ext_diff ht hf hu.1).div_const 2).differentiableWithinAt
  refine a1.eqOn_of_preconnected_of_eventuallyEq a2 hc.isPreconnected m0 ?_ (by rw [hS]; exact ⟨hw, hw'⟩)
  have hn : ∀ᶠ v : ℂ in 𝓝 0, |v.im| + |θ| < t :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using h2)
  filter_upwards [hn] with v hv using shiftE_eq ht hf hF hFf h1 hv

/-- **Continuation across the edges of the strip.** -/
theorem cross (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) {F : ℂ → ℂ} (hε : 0 < ε) (hF : SH ε F) (hFf : ∀ x : ℝ, F x = f x) :
    ∃ U : ℂ → ℂ, ∃ η, 0 < η ∧ η < t ∧ η ≤ ε ∧ (∀ w : ℂ, |w.im| < t + η → DifferentiableAt ℂ U w) ∧
      (∀ w : ℂ, |w.im| < t → U w = ext t f w / 2) ∧ ∀ v : ℂ, |v.im| < η → U (v + t * I) + U (v - t * I) = F v := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (ε/2) (t/2) := ⟨_, rfl⟩
  have h0 : 0 < θ := by rw [hθ]; exact lt_min (half_pos hε) (half_pos ht)
  have h1 : θ < ε := by rw [hθ]; exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have h2 : θ < t := by rw [hθ]; exact (min_le_right _ _).trans_lt (half_lt_self ht)
  have p1 : |θ| < ε := by rwa [abs_of_pos h0]
  have p2 : |-θ| < ε := by rwa [abs_neg, abs_of_pos h0]
  have q1 : |θ| < t := by rwa [abs_of_pos h0]
  have q2 : |-θ| < t := by rwa [abs_neg, abs_of_pos h0]
  have hUp : ∀ w : ℂ, 0 ≤ w.im → w.im < t → shiftE t θ F w = ext t f w / 2 := fun w a b =>
    shiftE_agree ht hf hF hFf p1 q1 (by rw [abs_of_nonneg a]; exact b) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hDn : ∀ w : ℂ, w.im ≤ 0 → -t < w.im → shiftE t (-θ) F w = ext t f w / 2 := fun w a b =>
    shiftE_agree ht hf hF hFf p2 q2 (by rw [abs_of_nonpos a]; linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨U, hU⟩ : ∃ U : ℂ → ℂ, U = fun w => if w.im < 0 then shiftE t (-θ) F w else shiftE t θ F w := ⟨_, rfl⟩
  have uDn : ∀ w : ℂ, w.im < 0 → U w = shiftE t (-θ) F w := fun w hw => by rw [hU]; exact ite_eq_left hw
  have uUp : ∀ w : ℂ, 0 ≤ w.im → U w = shiftE t θ F w := fun w hw => by rw [hU]; exact ite_eq_right (not_lt.2 hw)
  have hin : ∀ w : ℂ, |w.im| < t → U w = ext t f w / 2 := fun w hw => by
    have a := abs_lt.1 hw
    rcases lt_or_ge w.im 0 with h | h
    · rw [uDn w h, hDn w h.le a.1]
    · rw [uUp w h, hUp w h a.2]
  have hcf : ∀ x : ℝ, ContinuousAt f x := fun x => by
    have e : f = fun x : ℝ => (F x).re := by funext x; rw [hFf, ofReal_re]
    have a := (hF.diff x (by simpa using hε)).continuousAt
    have b : ContinuousAt (fun x : ℝ => F x) x := ContinuousAt.comp (f := fun x : ℝ => (x:ℂ)) a (by fun_prop)
    rw [e]; exact Complex.continuous_re.continuousAt.comp b
  refine ⟨U, θ, h0, h2, h1.le, fun w hw => ?_, hin, fun v hv => ?_⟩
  · have a := abs_lt.1 hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hn : ∀ᶠ v : ℂ in 𝓝 w, v.im < 0 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds h
      have e : U =ᶠ[𝓝 w] shiftE t (-θ) F := hn.mono fun v hv => uDn v hv
      exact (shiftE_diff ht hF p2 (abs_lt.2 ⟨by linarith, by linarith⟩)).congr_of_eventuallyEq e
    · have hw0 : |w.im| < t := by rw [h, abs_zero]; exact ht
      have hn : ∀ᶠ v : ℂ in 𝓝 w, |v.im| < t := (isOpen_lt (by fun_prop) continuous_const).mem_nhds hw0
      have e : U =ᶠ[𝓝 w] fun w => ext t f w / 2 := hn.mono fun v hv => hin v hv
      exact ((ext_diff ht hf hw0).div_const 2).congr_of_eventuallyEq e
    · have hn : ∀ᶠ v : ℂ in 𝓝 w, 0 < v.im := (isOpen_lt continuous_const (by fun_prop)).mem_nhds h
      have e : U =ᶠ[𝓝 w] shiftE t θ F := hn.mono fun v hv => uUp v (le_of_lt hv)
      exact (shiftE_diff ht hF p1 (abs_lt.2 ⟨by linarith, by linarith⟩)).congr_of_eventuallyEq e
  · have a := abs_lt.1 hv
    have i1 : (v + t * I).im = v.im + t := by simp
    have i2 : (v - t * I).im = v.im - t := by simp
    rw [uUp _ (by rw [i1]; linarith), uDn _ (by rw [i2]; linarith)]
    have hz := strip_zero (r := θ) (G := fun v => shiftE t θ F (v + t * I) + shiftE t (-θ) F (v - t * I) - F v)
      (fun v hv => ?_) (x₀ := 0) (Eventually.of_forall fun x => ?_).frequently hv
    · exact sub_eq_zero.1 hz
    · have b := abs_lt.1 hv
      have j1 : (v + t * I).im = v.im + t := by simp
      have j2 : (v - t * I).im = v.im - t := by simp
      have d1 : DifferentiableAt ℂ (fun v : ℂ => v + t * I) v := by fun_prop
      have d2 : DifferentiableAt ℂ (fun v : ℂ => v - t * I) v := by fun_prop
      have c1 := DifferentiableAt.comp (f := fun v : ℂ => v + t * I) v
        (shiftE_diff (w := v + t * I) ht hF p1 (by rw [j1]; exact abs_lt.2 ⟨by linarith, by linarith⟩)) d1
      have c2 := DifferentiableAt.comp (f := fun v : ℂ => v - t * I) v
        (shiftE_diff (w := v - t * I) ht hF p2 (by rw [j2]; exact abs_lt.2 ⟨by linarith, by linarith⟩)) d2
      exact (c1.add c2).sub (hF.diff v (hv.trans h1))
    · have h3 := ext_edge ht hf (hcf x)
      have l1 : Tendsto (fun y : ℝ => shiftE t θ F (x + y * I)) (𝓝[<] t) (𝓝 (shiftE t θ F (x + t * I))) := by
        have c := (shiftE_diff (w := x + t * I) ht hF p1 (by
          have : ((x:ℂ) + t * I).im = t := by simp
          rw [this]; exact abs_lt.2 ⟨by linarith, by linarith⟩)).continuousAt
        have d : ContinuousAt (fun y : ℝ => (x:ℂ) + y * I) t := by fun_prop
        exact (ContinuousAt.comp (f := fun y : ℝ => (x:ℂ) + y * I) c d).tendsto.mono_left nhdsWithin_le_nhds
      have l2 : Tendsto (fun y : ℝ => shiftE t (-θ) F (x - y * I)) (𝓝[<] t) (𝓝 (shiftE t (-θ) F (x - t * I))) := by
        have c := (shiftE_diff (w := x - t * I) ht hF p2 (by
          have : ((x:ℂ) - t * I).im = -t := by simp
          rw [this]; exact abs_lt.2 ⟨by linarith, by linarith⟩)).continuousAt
        have d : ContinuousAt (fun y : ℝ => (x:ℂ) - y * I) t := by fun_prop
        exact (ContinuousAt.comp (f := fun y : ℝ => (x:ℂ) - y * I) c d).tendsto.mono_left nhdsWithin_le_nhds
      have h4 : ∀ᶠ y in 𝓝[<] t, y ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
      have h5 := (l1.add l2).congr' (f₂ := fun y : ℝ => (ext t f (x + y * I) + ext t f (x - y * I)) / 2) (by
        filter_upwards [h4] with y hy
        have k1 : ((x:ℂ) + y * I).im = y := by simp
        have k2 : ((x:ℂ) - y * I).im = -y := by simp
        rw [hUp _ (by rw [k1]; exact hy.1.le) (by rw [k1]; exact hy.2),
          hDn _ (by rw [k2]; linarith [hy.1]) (by rw [k2]; linarith [hy.2])]
        ring)
      have h6 := tendsto_nhds_unique h5 h3
      change shiftE t θ F (x + t * I) + shiftE t (-θ) F (x - t * I) - F x = 0
      rw [h6, hFf, sub_self]

#print axioms cross
#print axioms SH.soft_fill

end XXZ.AnnalsGibbs.TBA.Smooth
