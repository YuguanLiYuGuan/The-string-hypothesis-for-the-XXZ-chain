import AnnalsGibbs.ClaudeTBAGapD
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Topology

/-!
The functions I of Section 5.1 at a fixed point x as functions of the height.  If cosh(bκ) Φ(κ) is integrable then
(2π)⁻¹ ∫ (π sinh(wκ)/κ) Φ(κ) e^{-iκx} dκ is holomorphic for |Re w| < b.  So y ↦ Jf Φ x y is real-analytic for |y| < b
with the derivative π mulC Φ y x, and both are continuous for |y| ≤ b.  An analytic function on an interval which is not
identically zero vanishes on a null set only.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

/-! ### Holomorphic dependence on the height -/

/-- sinh(wκ)/κ for complex w, equal to w at κ = 0. -/
def shC (w : ℂ) (κ : ℝ) : ℂ := if κ = 0 then w else Complex.sinh (w * κ) / κ

theorem shC_real (y κ : ℝ) : shC y κ = ((shc y κ : ℝ) : ℂ) := by
  unfold shC shc
  split_ifs
  · rfl
  · push_cast; rfl

theorem shC_meas (w : ℂ) : Measurable (shC w) := by
  unfold shC
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem shC_deriv (κ : ℝ) (w : ℂ) : HasDerivAt (fun w => shC w κ) (Complex.cosh (w * κ)) w := by
  unfold shC
  by_cases h : κ = 0
  · subst h
    simp only [ite_true, ofReal_zero, mul_zero, Complex.cosh_zero]
    exact hasDerivAt_id' w
  · simp only [ite_eq_right h]
    have h0 : (κ : ℂ) ≠ 0 := by exact_mod_cast h
    have h1 : HasDerivAt (fun w : ℂ => w * κ) (κ : ℂ) w := by simpa using (hasDerivAt_id w).mul_const (κ : ℂ)
    refine (h1.csinh.div_const (κ : ℂ)).congr_deriv ?_
    field_simp

theorem cosh_strip {w : ℂ} {b : ℝ} (hw : |w.re| ≤ b) (κ : ℝ) : ‖Complex.cosh (w * κ)‖ ≤ Real.cosh (b * κ) := by
  have h1 : ∀ z : ℂ, ‖Complex.cosh z‖ ≤ Real.cosh z.re := fun z => by
    have h := norm_add_le (cexp z) (cexp (-z))
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h
    rw [Complex.cosh, Real.cosh_eq, norm_div, Complex.norm_two]
    linarith
  refine (h1 _).trans ?_
  have e : (w * (κ:ℂ)).re = w.re * κ := by simp
  rw [e, Real.cosh_le_cosh, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hw.trans (le_abs_self b)) (abs_nonneg _)

theorem shC_le {w : ℂ} {b : ℝ} (hw : |w.re| ≤ b) (κ : ℝ) : ‖shC w κ‖ ≤ Real.cosh (b * κ) * ‖w‖ := by
  have hb := (abs_nonneg _).trans hw
  have hs : Convex ℝ {w : ℂ | |w.re| ≤ b} := by
    have h1 : {w : ℂ | |w.re| ≤ b} = Complex.reLm ⁻¹' Icc (-b) b := by ext w; simp [abs_le]
    rw [h1]; exact (convex_Icc (-b) b).linear_preimage Complex.reLm
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun v _ => (shC_deriv κ v).hasDerivWithinAt)
    (fun v hv => cosh_strip hv κ) (x := 0) (y := w) (by simpa using hb) hw
  have h0 : shC 0 κ = 0 := by unfold shC; split_ifs <;> simp
  simpa [h0] using h

variable {b : ℝ} {Φ : ℝ → ℂ}

/-- (2π)⁻¹ ∫ (π sinh(wκ)/κ) Φ(κ) e^{-iκx} dκ for complex w. -/
def mulZ (Φ : ℝ → ℂ) (x : ℝ) (w : ℂ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ κ : ℝ, (π * shC w κ) * Φ κ * cexp (-(κ * x * I))

theorem mulZ_real (Φ : ℝ → ℂ) (x y : ℝ) : mulZ Φ x y = mulS Φ y x := by
  unfold mulZ mulS
  simp only [shC_real, ofReal_mul]

theorem norm_osc' (κ x : ℝ) : ‖cexp (-(κ * x * I))‖ = 1 := by
  have h := norm_wave κ x
  rwa [ofReal_im, mul_zero, Real.exp_zero] at h

theorem mulZ_diff (h : Decay b Φ) (x : ℝ) {w : ℂ} (hw : |w.re| < b) : DifferentiableAt ℂ (mulZ Φ x) w := by
  have hπ := Real.pi_pos
  have nπ : ‖(π:ℂ)‖ = π := by rw [norm_real, Real.norm_of_nonneg hπ.le]
  have hc : Continuous fun κ : ℝ => cexp (-(κ * x * I)) := by fun_prop
  have hs : {w : ℂ | |w.re| < b} ∈ 𝓝 w := (isOpen_lt (by fun_prop) continuous_const).mem_nhds hw
  have hF : ∀ v, AEStronglyMeasurable (fun κ : ℝ => (π * shC v κ) * Φ κ * cexp (-(κ * x * I))) volume := fun v =>
    (((shC_meas v).const_mul (π:ℂ)).aestronglyMeasurable.mul h.1).mul hc.aestronglyMeasurable
  have hF' : AEStronglyMeasurable (fun κ : ℝ => (π * Complex.cosh (w * κ)) * Φ κ * cexp (-(κ * x * I))) volume := by
    have h1 : Continuous fun κ : ℝ => (π * Complex.cosh (w * κ) : ℂ) := by fun_prop
    exact (h1.aestronglyMeasurable.mul h.1).mul hc.aestronglyMeasurable
  have hi : Integrable fun κ : ℝ => (π * shC w κ) * Φ κ * cexp (-(κ * x * I)) := by
    refine (h.2.const_mul (π * ‖w‖)).mono' (hF w) (Eventually.of_forall fun κ => ?_)
    rw [norm_mul, norm_osc', mul_one, norm_mul, norm_mul, nπ]
    calc π * ‖shC w κ‖ * ‖Φ κ‖ ≤ π * (Real.cosh (b * κ) * ‖w‖) * ‖Φ κ‖ := by gcongr; exact shC_le hw.le κ
      _ = _ := by ring
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ) (x₀ := w) (s := {w : ℂ | |w.re| < b})
    (F := fun (v : ℂ) (κ : ℝ) => (π * shC v κ) * Φ κ * cexp (-(κ * x * I)))
    (F' := fun (v : ℂ) (κ : ℝ) => (π * Complex.cosh (v * κ)) * Φ κ * cexp (-(κ * x * I)))
    (bound := fun κ => π * (Real.cosh (b * κ) * ‖Φ κ‖)) hs (Eventually.of_forall hF) hi hF'
    (Eventually.of_forall fun κ v hv => by
      rw [norm_mul, norm_osc', mul_one, norm_mul, norm_mul, nπ, mul_assoc]
      gcongr
      exact cosh_strip (le_of_lt hv) κ) (h.2.const_mul π)
    (Eventually.of_forall fun κ v _ => (((shC_deriv κ v).const_mul (π:ℂ)).mul_const (Φ κ)).mul_const _)
  exact (h1.2.const_mul _).differentiableAt

/-- y ↦ J(x,y) is real-analytic in the open strip. -/
theorem Jf_ana (h : Decay b Φ) (x : ℝ) {y : ℝ} (hy : |y| < b) : AnalyticAt ℝ (Jf Φ x) y := by
  have hs : {w : ℂ | |w.re| < b} ∈ 𝓝 (y:ℂ) := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hy)
  have h1 : AnalyticAt ℂ (mulZ Φ x) (y:ℂ) :=
    DifferentiableOn.analyticAt (fun w hw => (mulZ_diff h x hw).differentiableWithinAt) hs
  have h2 := h1.re_ofReal
  have e : (fun y : ℝ => (mulZ Φ x y).re) = Jf Φ x := funext fun y => by rw [mulZ_real]; rfl
  rwa [e] at h2

theorem Jf_deriv (h : Decay b Φ) (x : ℝ) {y : ℝ} (hy : |y| < b) : HasDerivAt (Jf Φ x) (π * (mulC Φ y x).re) y := by
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (mulS_deriv h hy x)
  refine h1.congr_deriv ?_
  rw [reCLM_apply, re_ofReal_mul]

theorem mulC_ana (h : Decay b Φ) (x : ℝ) {y : ℝ} (hy : |y| < b) : AnalyticAt ℝ (fun y => (mulC Φ y x).re) y := by
  have h1 := (Jf_ana h x hy).deriv.const_smul (c := π⁻¹)
  refine h1.congr ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with v hv
  rw [Pi.smul_apply, (Jf_deriv h x hv).deriv, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

/-- J and its derivative are continuous up to the edges of the strip. -/
theorem Jf_cont (h : Decay b Φ) (x : ℝ) : ContinuousOn (Jf Φ x) {y : ℝ | |y| ≤ b} := by
  have hπ := Real.pi_pos
  have hc : Continuous fun κ : ℝ => cexp (-(κ * x * I)) := by fun_prop
  have key : ContinuousOn (fun y : ℝ => ∫ κ : ℝ, ((π * shc y κ : ℝ) : ℂ) * Φ κ * cexp (-(κ * x * I))) {y | |y| ≤ b} := by
    refine continuousOn_of_dominated (bound := fun κ => π * b * (Real.cosh (b * κ) * ‖Φ κ‖))
      (fun y _ => (mulS_meas h y).mul hc.aestronglyMeasurable) (fun y hy => Eventually.of_forall fun κ => ?_)
      (h.2.const_mul _) (Eventually.of_forall fun κ => Continuous.continuousOn ?_)
    · rw [norm_mul, norm_osc', mul_one, norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hπ]
      calc π * |shc y κ| * ‖Φ κ‖ ≤ π * (b * Real.cosh (b * κ)) * ‖Φ κ‖ := by gcongr; exact shc_le hy κ
        _ = _ := by ring
    · have h1 : Continuous fun y => shc y κ := continuous_iff_continuousAt.2 fun y => (shc_deriv κ y).continuousAt
      fun_prop
  exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul key)

theorem mulC_re_cont (h : Decay b Φ) (x : ℝ) : ContinuousOn (fun y : ℝ => (mulC Φ y x).re) {y : ℝ | |y| ≤ b} := by
  have h0 := mulC_cont h
  generalize mulC Φ = F at h0 ⊢
  exact Complex.continuous_re.comp_continuousOn (h0.comp (Continuous.prodMk_right x).continuousOn fun y hy => hy)

/-- The one-sided derivative at the upper edge. -/
theorem Jf_edge (h : Decay b Φ) (hb : 0 < b) (x : ℝ) : HasDerivWithinAt (Jf Φ x) (π * (mulC Φ b x).re) (Iic b) b := by
  have hm : (b:ℝ) ∈ {y : ℝ | |y| ≤ b} := (abs_of_pos hb).le
  have hs : Ioo (-b) b ⊆ {y : ℝ | |y| ≤ b} := fun y hy => (abs_lt.2 hy).le
  have hn : Ioo (-b) b ∈ 𝓝[<] b := Ioo_mem_nhdsLT (by linarith)
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (-b) b)
    (fun y hy => (Jf_deriv h x (abs_lt.2 hy)).differentiableAt.differentiableWithinAt)
    ((Jf_cont h x b hm).mono hs) hn ?_
  have h1 : Tendsto (fun y => π * (mulC Φ y x).re) (𝓝[<] b) (𝓝 (π * (mulC Φ b x).re)) := by
    refine Tendsto.const_mul _ ?_
    refine ((mulC_re_cont h x b hm).mono hs).tendsto.mono_left ?_
    exact nhdsWithin_le_iff.2 hn
  refine h1.congr' ?_
  filter_upwards [hn] with y hy
  exact (Jf_deriv h x (abs_lt.2 hy)).deriv.symm

/-! ### The edge factors -/

theorem den_pos {x : ℝ} (hx : x ≠ 0) (s : ℝ) : 0 < Real.cosh x + Real.cos s := by
  have h1 := Real.one_lt_cosh.2 hx
  have h2 := Real.neg_one_le_cos s
  linarith

theorem den_pos' {s : ℝ} (hs : |s| < π) (x : ℝ) : 0 < Real.cosh x + Real.cos s := by
  have h1 := Real.one_le_cosh x
  have h2 : -1 < Real.cos s := by
    rw [← Real.cos_abs, ← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg s) le_rfl hs
  linarith

theorem Th_deriv {x s : ℝ} (h : 0 < Real.cosh x + Real.cos s) : HasDerivAt (Th x) (Th' x s) s := by
  have h1 : HasDerivAt (fun s => (Real.cosh x + Real.cos s) / 2) (-Real.sin s / 2) s :=
    ((Real.hasDerivAt_cos s).const_add _).div_const 2
  refine ((h1.log (by positivity)).div_const 2).congr_deriv ?_
  have h2 := h.ne'
  unfold Th'
  field_simp

theorem Th_ana {x s : ℝ} (h : 0 < Real.cosh x + Real.cos s) : AnalyticAt ℝ (Th x) s := by
  have h1 : AnalyticAt ℝ (fun s => (Real.cosh x + Real.cos s) / 2) s :=
    (analyticAt_const.add Real.analyticAt_cos).div analyticAt_const two_ne_zero
  exact (h1.log (by positivity)).div analyticAt_const two_ne_zero

theorem Th'_ana {x s : ℝ} (h : 0 < Real.cosh x + Real.cos s) : AnalyticAt ℝ (Th' x) s :=
  (Real.analyticAt_sin.div (analyticAt_const.mul (analyticAt_const.add Real.analyticAt_cos)) (mul_pos two_pos h).ne').neg

/-- Th'(x, πc) = -π K_c(x). -/
theorem Th'_KK (x c : ℝ) : Th' x (π * c) = -(π * KK c x) := by
  unfold Th' KK
  rw [mul_assoc 2 π, mul_left_comm 2 π, ← mul_div_assoc, mul_div_mul_left _ _ Real.pi_ne_zero]

/-! ### Zeros and signs -/

/-- An analytic function on an interval is identically zero there or vanishes on a null set. -/
theorem null_zeros {g : ℝ → ℝ} {a b : ℝ} (hg : AnalyticOnNhd ℝ g (Ioo a b)) (h0 : ¬ ∀ t ∈ Ioo a b, g t = 0) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b → g t ≠ 0 := by
  push Not at h0
  obtain ⟨t, ht, h1⟩ := h0
  have h2 := hg.preimage_zero_mem_codiscreteWithin h1 ht (isConnected_Ioo (ht.1.trans ht.2))
  have h3 := ae_restrict_le_codiscreteWithin (μ := volume) measurableSet_Ioo h2
  exact (ae_restrict_iff' measurableSet_Ioo).1 h3

/-- If g vanishes on (0,b) then its value and its one-sided derivative at 0 vanish. -/
theorem zero_edge {g : ℝ → ℝ} {b D : ℝ} (hb : 0 < b) (hd : HasDerivWithinAt g D (Ici 0) 0)
    (h : ∀ t ∈ Ioo 0 b, g t = 0) : g 0 = 0 ∧ D = 0 := by
  have h1 : g =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht using h t ht
  have hd' : HasDerivWithinAt g D (Ioi 0) 0 := hd.mono Ioi_subset_Ici_self
  have h2 : g 0 = 0 := tendsto_nhds_unique (hd'.continuousWithinAt.tendsto.congr' h1) tendsto_const_nhds
  refine ⟨h2, ?_⟩
  have h3 := hd'.congr_of_eventuallyEq h1.symm h2.symm
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi 0) h3 (hasDerivWithinAt_const _ _ _)

/-- If g(b) = 0 and the left derivative at b is positive then g is negative before b. -/
theorem neg_edge {g : ℝ → ℝ} {b D : ℝ} (hb : 0 < b) (hd : HasDerivWithinAt g D (Iic b) b) (hD : 0 < D) (h0 : g b = 0)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → 0 ≤ g t) : False := by
  have h1 : Tendsto (slope g b) (𝓝[<] b) (𝓝 D) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (hd.mono Iio_subset_Iic_self)
  have h2 : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo 0 b ∧ g t < 0 := by
    filter_upwards [h1.eventually (lt_mem_nhds hD), Ioo_mem_nhdsLT hb] with t ht ht'
    refine ⟨ht', ?_⟩
    rw [slope_def_field, h0, sub_zero] at ht
    have h3 : t - b < 0 := by linarith [ht'.2]
    by_contra h4
    exact absurd ht (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 h4) h3.le))
  obtain ⟨c, hc, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show b - 1 < b by linarith)).1 h2
  have h4 : volume (Ioo c b) = 0 := by
    refine measure_mono_null (fun t ht => ?_) (ae_iff.1 h)
    have h5 := h3 ht
    exact fun h6 => absurd (h6 h5.1) (not_le.2 h5.2)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h4
  have : c < b := hc
  linarith

#print axioms Jf_ana
#print axioms Jf_edge
#print axioms null_zeros
#print axioms neg_edge
end XXZ.AnnalsGibbs.TBA.Ang
end
