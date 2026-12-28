import ComplexTrace
import Moving

/-! Away from zero frequency the normalized complex trace decays
exponentially, uniformly for real fields in a neighborhood of z.
The first proof adapts moving_field_gap from Moving.lean to the full
operator, before restriction to admissible sites. The remaining factor
contains both boundary norms and one inverse Perron eigenvalue, as the
chain has one more site than transfers. -/
noncomputable section
open Filter Set
open scoped Topology Classical
namespace XXZ.AnnalsGibbs.Original

theorem oneStep_moving_field_gap (b Δ : ℝ) {J : Set ℝ} (hJ : IsCompact J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ z ∈ J, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      ∀ n : ℕ, ‖oneStep b Δ (z + θ * Complex.I) ^ n‖ / lambda b Δ z ^ n ≤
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
  exact hu

/-- The real part of the centering factor cancels the linear term in
the pressure, leaving precisely the power corresponding to n+1 sites. -/
theorem complex_trace_norm (b Δ x θ : ℝ) (n : ℕ) :
    ‖complexFreeZ b Δ (n+1) ((x : ℂ) + θ * Complex.I) /
      Complex.exp (((n+1 : ℕ) : ℂ) * (Gibbs.Bond.pressure b Δ x : ℂ))‖ =
      ‖complexLeft b ((x : ℂ) + θ * Complex.I)
        ((oneStep b Δ ((x : ℂ) + θ * Complex.I) ^ n) rightEnd)‖ / lambda b Δ x ^ (n+1) := by
  let w := (x : ℂ) + θ * Complex.I
  have hre : w.re = x := by simp [w]
  have hr (m : ℕ) : (-w * (m : ℂ) / 2).re -
      ((m : ℂ) * (Gibbs.Bond.pressure b Δ x : ℂ)).re =
      -((m : ℝ) * Real.log (lambda b Δ x)) := by
    rw [gibbs_pressure, Complex.div_ofNat_re]
    simp only [Complex.mul_re, Complex.neg_re, hre, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, mul_zero, zero_mul, sub_zero]
    ring
  rw [complex_trace, complexPath, norm_div, norm_mul, Complex.norm_exp, Complex.norm_exp,
    mul_comm (Real.exp _), mul_div_assoc, ← Real.exp_sub, hr (n+1), Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log (lambda_pos _ _ _), div_eq_mul_inv]

private def edgeNorm (b Δ : ℝ) (p : ℝ × ℝ) :=
  ‖complexLeft b ((p.1 : ℂ) + p.2 * Complex.I)‖ * ‖rightEnd‖ / lambda b Δ p.1

private theorem edgeNorm_continuous (b Δ : ℝ) : Continuous (edgeNorm b Δ) := by
  have hl : Continuous (complexLeft b) :=
    continuous_iff_continuousAt.mpr fun w => (analytic_left b w).continuousAt
  have hw : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) := by fun_prop
  exact ((hl.comp hw).norm.mul continuous_const).div
    ((lambda_continuous_field b Δ).comp continuous_fst) (fun _ => (lambda_pos _ _ _).ne')

private theorem trace_le_power (b Δ x θ : ℝ) (n : ℕ) :
    ‖complexFreeZ b Δ (n+1) ((x : ℂ) + θ * Complex.I) /
      Complex.exp (((n+1 : ℕ) : ℂ) * (Gibbs.Bond.pressure b Δ x : ℂ))‖ ≤
    edgeNorm b Δ (x,θ) *
      (‖oneStep b Δ ((x : ℂ) + θ * Complex.I) ^ n‖ / lambda b Δ x ^ n) := by
  rw [complex_trace_norm]
  let ℓ := complexLeft b ((x : ℂ) + θ * Complex.I)
  let T := oneStep b Δ ((x : ℂ) + θ * Complex.I)
  calc
    _ ≤ ‖ℓ‖ * (‖T ^ n‖ * ‖rightEnd‖) / lambda b Δ x ^ (n+1) :=
      div_le_div_of_nonneg_right ((ℓ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((T ^ n).le_opNorm rightEnd) (norm_nonneg _)))
        (pow_nonneg (lambda_pos _ _ _).le _)
    _ = _ := by
      unfold edgeNorm ℓ T
      rw [pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem far_arc (b Δ z : ℝ) {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ x : ℝ in 𝓝 z, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      ∀ n : ℕ, 0 < n → ‖complexFreeZ b Δ n ((x : ℂ) + θ * Complex.I) /
        Complex.exp (n * (Gibbs.Bond.pressure b Δ x : ℂ))‖ ≤ C * Real.exp (-γ * n) := by
  let J := Icc (z - 1) (z + 1)
  have hJ : IsCompact J := isCompact_Icc
  have hmem : J ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
  have hne : (J ×ˢ {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi}).Nonempty := by
    refine ⟨(z,δ), mem_of_mem_nhds hmem, ?_, ?_⟩
    · exact (abs_of_pos hδ).symm.le
    · exact (abs_of_pos hδ).le.trans hπ.le
  obtain ⟨p,_,hmax⟩ := (hJ.prod (compact_frequencies δ)).exists_isMaxOn hne
    (edgeNorm_continuous b Δ).continuousOn
  obtain ⟨C,γ,hC,hγ,hpow⟩ := oneStep_moving_field_gap b Δ hJ hδ
  let B := max (edgeNorm b Δ p) 1
  have hB : 0 < B := one_pos.trans_le (le_max_right _ _)
  refine ⟨B * C * Real.exp γ, γ, by positivity, hγ, ?_⟩
  filter_upwards [hmem] with x hx
  intro θ h₁ h₂
  have hle : edgeNorm b Δ (x,θ) ≤ B :=
    (hmax (show (x,θ) ∈ J ×ˢ {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi} from
      ⟨hx,h₁,h₂⟩)).trans (le_max_left _ _)
  rintro (_|n) hn
  · contradiction
  refine (trace_le_power b Δ x θ n).trans ?_
  calc
    _ ≤ B * (C * Real.exp (-γ * n)) :=
      mul_le_mul hle (hpow x hx θ h₁ h₂ n)
        (div_nonneg (norm_nonneg _) (pow_nonneg (lambda_pos _ _ _).le _)) hB.le
    _ = _ := by
      rw [mul_assoc (B * C), ← Real.exp_add, Nat.cast_add, Nat.cast_one,
        show γ + -γ * ((n : ℝ) + 1) = -γ * n by ring, mul_assoc]

end XXZ.AnnalsGibbs.Original
