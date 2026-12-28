import LegalResult

/-! The fields z_L in Fourier inversion need not be constant.
Compare the weights before taking the spectral radius. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical
namespace XXZ.AnnalsGibbs.Original

theorem rate_field_lower (b Δ z w : ℝ) (s t : Triple) :
    Real.exp (-|z-w|) * rate b Δ z s t ≤ rate b Δ w s t := by
  unfold rate
  split
  · rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      ((even_events t.2.1.balanced).pow_nonneg _)
    split
    · linarith [le_abs_self (z-w)]
    · linarith [abs_nonneg (z-w)]
  · simp

theorem step_field_lower (b Δ z w : ℝ) (u : RSpace) (hu : 0 ≤ u) :
    Real.exp (-|z-w|) • realStep b Δ z u ≤ realStep b Δ w u := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_smul (Real.exp (-|z-w|)) (realStep b Δ z u),
    realStep_ae b Δ z u (Filter.EventuallyEq.refl _ _),
    realStep_ae b Δ w u (Filter.EventuallyEq.refl _ _),
    realRow_integrable b Δ z u,realRow_integrable b Δ w u,
    ae_shared (Measure.ae_ae_of_ae_prod ((Lp.coeFn_nonneg _).mpr hu))] with s hs hz hw hi hj hp
  rw [hs,Pi.smul_apply,hz,hw,smul_eq_mul,realRow,realRow,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _) hj ?_
  filter_upwards [hp] with q hq
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rate_field_lower _ _ _ _ _ _) hq

theorem radius_field_lower (b Δ z w : ℝ) :
    Real.exp (-|z-w|) * lambda b Δ z ≤ lambda b Δ w := by
  obtain ⟨u,hp,hn,he⟩ := (principal_real b Δ z).1
  apply Lp.le_gelfandRadius_of_smul_le (step_pos b Δ w) hp hn
    (mul_nonneg (Real.exp_pos _).le (lambda_pos _ _ _).le)
  rw [mul_smul,← he]
  exact step_field_lower b Δ z w _ hp

theorem log_radius_lipschitz (b Δ : ℝ) :
    LipschitzWith 1 (fun z => Real.log (lambda b Δ z)) := by
  have h (z w : ℝ) : Real.log (lambda b Δ z) - Real.log (lambda b Δ w) ≤ |z-w| := by
    have hp := lambda_pos b Δ z
    have ht := Real.log_le_log (mul_pos (Real.exp_pos _) hp) (radius_field_lower b Δ z w)
    rw [Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp] at ht
    linarith
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  have hl := h w z
  rw [abs_sub_comm w z] at hl
  exact abs_le.mpr ⟨by linarith, h z w⟩

theorem lambda_continuous_field (b Δ : ℝ) : Continuous (lambda b Δ) := by
  simpa only [Function.comp_def,Real.exp_log (lambda_pos _ _ _)] using
    Real.continuous_exp.comp (log_radius_lipschitz b Δ).continuous

theorem moving_field_gap (b Δ : ℝ) {J : Set ℝ} (hJ : IsCompact J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ z ∈ J, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      ∀ n : ℕ, ‖legalStep b Δ (z + θ * Complex.I) ^ n‖ / lambda b Δ z ^ n ≤
        C * Real.exp (-γ * n) := by
  let f (p : ℝ × ℝ) := ((lambda b Δ p.1 : ℂ)⁻¹) • tilt b Δ p.1 p.2
  have ht : Continuous (oneStep b Δ) :=
    continuous_iff_continuousAt.mpr fun w => (oneStep_analytic_field b Δ w).continuousAt
  have hf : Continuous f := by
    have he : Continuous (fun p : ℝ × ℝ => (lambda b Δ p.1 : ℂ)⁻¹) :=
      (Complex.continuous_ofReal.comp ((lambda_continuous_field b Δ).comp
        continuous_fst)).inv₀ fun _ => Complex.ofReal_ne_zero.mpr (lambda_pos _ _ _).ne'
    exact he.smul (ht.comp (show Continuous (fun p : ℝ × ℝ =>
      (p.1 : ℂ) + p.2 * Complex.I) by fun_prop))
  have hg : ∀ p ∈ J ×ˢ {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi},
      spectralRadius ℂ (f p) < ENNReal.ofReal 1 := by
    rintro ⟨z,θ⟩ ⟨_,h₁,h₂⟩
    have h := twist_gap b Δ z (θ := θ) (hδ.trans_le h₁) h₂
    have hp := lambda_pos b Δ z
    rw [spectrum.spectralRadius_eq_gelfandRadius,ENNReal.ofReal_lt_ofReal_iff hp] at h
    change spectralRadius ℂ ((lambda b Δ z : ℂ)⁻¹ • tilt b Δ z θ) < _
    rw [spectrum.spectralRadius_eq_gelfandRadius,ENNReal.ofReal_lt_ofReal_iff one_pos,
      gelfandRadius_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
      inv_mul_lt_iff₀ hp,mul_one]
    exact h
  obtain ⟨C,q,hC,hq,hq',h⟩ := compact_power_bound (hJ.prod (compact_frequencies δ))
    hf one_pos hg
  refine ⟨C,-Real.log q,hC,neg_pos.mpr (Real.log_neg hq hq'),fun z hz θ h₁ h₂ n => ?_⟩
  have hp := lambda_pos b Δ z
  have hu := (h (z,θ) ⟨hz,h₁,h₂⟩).2 n
  change ‖((lambda b Δ z : ℂ)⁻¹ • tilt b Δ z θ) ^ n‖ ≤ C * q ^ n at hu
  rw [smul_pow,norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
    inv_pow,← div_eq_inv_mul] at hu
  rw [neg_neg,mul_comm (Real.log q),Real.exp_nat_mul,Real.exp_log hq]
  exact (div_le_div_of_nonneg_right (legal_power_bound _ _ _ n)
    (pow_nonneg hp.le _)).trans hu

end XXZ.AnnalsGibbs.Original
