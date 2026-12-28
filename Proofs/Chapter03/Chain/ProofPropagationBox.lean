import ProofPropagationContinuity

/-! Uniform Fourier-arc estimates on compact sets of real parameters. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Propagation
open MeasureTheory Set Filter
open scoped Classical Topology

variable {b Δ z θ r : ℝ} {f : H} {μ : ℂ}

open Gibbs.Centered.Cluster
set_option maxHeartbeats 1500000
abbrev RealParams := ℝ × ℝ × ℝ
def point (p : RealParams) : Parameters := (p.1,p.2.1,p.2.2)
def radius (p : RealParams) := lambda p.2.1 p.1 p.2.2

theorem point_continuous : Continuous point := by unfold point; fun_prop

theorem op_branch (p : RealParams) :
    ∃ t P, AnalyticBranch (id : Operator → Operator) (transfer (point p))
      (radius p) (leftEnd p.2.1 p.2.2) rightEnd t P := by
  obtain ⟨v,ψ,h⟩ := perron_data p.2.1 p.1 p.2.2
  obtain ⟨hF⟩ := perron_normalized h
  have ha : (radius p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambda_pos _ _ _).ne'
  have hi : AnalyticAt ℂ (id : Operator → Operator) (transfer (point p)) :=
    (ContinuousLinearMap.id ℂ Operator).analyticAt _
  obtain ⟨t,P,hb,_⟩ := analytic_branch hF ha hi rfl
  exact ⟨t,P,hb⟩

theorem continuous_radius : Continuous radius := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨t,P,h⟩ := op_branch p
  have hc := continuous_transfer.comp point_continuous
  have ht : ContinuousAt (fun q => (t (transfer (point q))).re) p :=
    Complex.continuous_re.continuousAt.comp (h.root.continuousAt.comp (f := transfer ∘ point) (hc.continuousAt (x := p)))
  refine ht.congr ?_
  filter_upwards [(hc.tendsto p).eventually h.near] with q hq
  have he : t (transfer (point q)) = ↑(radius q) :=
    gap_identifies_lambda q.2.1 q.1 q.2.2 hq.1 hq.2
  rw [he,Complex.ofReal_re]

theorem compact_gap {K : Set RealParams} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ p ∈ K, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      ∀ n : ℕ, ‖legalStep p.2.1 p.1 (p.2.2 + θ * Complex.I) ^ n‖ / radius p ^ n ≤
        C * Real.exp (-γ * n) := by
  let U (q : RealParams × ℝ) := ((radius q.1 : ℂ)⁻¹) • tilt q.1.2.1 q.1.1 q.1.2.2 q.2
  have hu : Continuous U := by
    have hr : Continuous (fun q : RealParams × ℝ => (radius q.1 : ℂ)⁻¹) :=
      (Complex.continuous_ofReal.comp (continuous_radius.comp continuous_fst)).inv₀
        fun _ => Complex.ofReal_ne_zero.mpr (lambda_pos _ _ _).ne'
    let v := fun q : RealParams × ℝ => ((q.1.1:ℂ), (q.1.2.1:ℂ), (q.1.2.2:ℂ) + q.2 * Complex.I)
    change Continuous (fun q : RealParams × ℝ => (radius q.1 : ℂ)⁻¹ • transfer (v q))
    exact hr.smul (continuous_transfer.comp
      (show Continuous (fun q : RealParams × ℝ =>
        ((q.1.1:ℂ), (q.1.2.1:ℂ), (q.1.2.2:ℂ) + q.2 * Complex.I)) by fun_prop))
  have hg : ∀ q ∈ K ×ˢ {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi},
      spectralRadius ℂ (U q) < ENNReal.ofReal 1 := by
    rintro ⟨p,θ⟩ ⟨_,h₁,h₂⟩
    have h := twist_gap p.2.1 p.1 p.2.2 (θ := θ) (hδ.trans_le h₁) h₂
    have hp := lambda_pos p.2.1 p.1 p.2.2
    rw [spectrum.spectralRadius_eq_gelfandRadius,ENNReal.ofReal_lt_ofReal_iff hp] at h
    change spectralRadius ℂ ((lambda p.2.1 p.1 p.2.2 : ℂ)⁻¹ • tilt p.2.1 p.1 p.2.2 θ) < _
    rw [spectrum.spectralRadius_eq_gelfandRadius,ENNReal.ofReal_lt_ofReal_iff one_pos,
      gelfandRadius_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
      inv_mul_lt_iff₀ hp,mul_one]
    exact h
  obtain ⟨C,q,hC,hq,hq',h⟩ := compact_power_bound (hK.prod (compact_frequencies δ)) hu one_pos hg
  refine ⟨C,-Real.log q,hC,neg_pos.mpr (Real.log_neg hq hq'),fun p hp θ h₁ h₂ n => ?_⟩
  have hpos : 0 < radius p := lambda_pos _ _ _
  have hpow := (h (p,θ) ⟨hp,h₁,h₂⟩).2 n
  change ‖((radius p : ℂ)⁻¹ • tilt p.2.1 p.1 p.2.2 θ) ^ n‖ ≤ C * q ^ n at hpow
  rw [smul_pow,norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hpos.le,
    inv_pow,← div_eq_inv_mul] at hpow
  rw [neg_neg,mul_comm (Real.log q),Real.exp_nat_mul,Real.exp_log hq]
  exact (div_le_div_of_nonneg_right (legal_power_bound _ _ _ n) (pow_nonneg hpos.le _)).trans hpow

#print axioms point_continuous
#print axioms op_branch
#print axioms continuous_radius
#print axioms compact_gap
end XXZ.AnnalsGibbs.Original.Propagation
end
