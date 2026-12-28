import ProofPropagationBox
import FarArc

/-! Uniform far-arc bound on the whole parameter box. Keep the
unrestricted oneStep norm at the last step of compact_gap, since
complex_trace_norm uses the original oneStep, not its restriction.
The trace comparison extends the private estimate of FarArc.lean. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Propagation
open MeasureTheory Set Filter Gibbs.Centered.Cluster
open scoped Classical Topology
set_option maxHeartbeats 1500000

theorem compact_gap_full {K : Set RealParams} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ p ∈ K, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      ∀ n : ℕ, ‖oneStep p.2.1 p.1 (p.2.2 + θ * Complex.I) ^ n‖ / radius p ^ n ≤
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
  exact hpow



private def edge (x : RealParams × ℝ) :=
  ‖complexLeft x.1.2.1 ((x.1.2.2 : ℂ) + x.2 * Complex.I)‖ * ‖rightEnd‖ / radius x.1

private theorem edge_continuous : Continuous edge := by
  let s (x : RealParams × ℝ) := ((x.1.2.1:ℂ),(x.1.2.2:ℂ)+x.2*Complex.I)
  have hs : Continuous s := by unfold s; fun_prop
  have hl : Continuous pairLeft :=
    continuous_iff_continuousAt.mpr fun w => (analytic_pairLeft w).continuousAt
  have he (x : RealParams × ℝ) : pairLeft (s x) =
      complexLeft x.1.2.1 (x.1.2.2+x.2*Complex.I) := by
    simp only [s,pairLeft,pairStep,left_read]
  unfold edge
  simp_rw [← he]
  exact ((hl.comp hs).norm.mul continuous_const).div
    (continuous_radius.comp continuous_fst) (fun _ => (lambda_pos _ _ _).ne')

private theorem trace_le_power (b Δ x θ : ℝ) (n : ℕ) :
    ‖complexFreeZ b Δ (n+1) ((x : ℂ) + θ * Complex.I) /
      Complex.exp (((n+1 : ℕ) : ℂ) * (Gibbs.Bond.pressure b Δ x : ℂ))‖ ≤
    edge ((Δ,b,x),θ) *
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
      unfold edge radius ℓ T
      rw [pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem far_all (b Δ z : ℝ) {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ u : RealParams in 𝓝 (Δ,b,z), ∀ θ : ℝ,
      δ ≤ |θ| → |θ| ≤ Real.pi → ∀ n : ℕ, 0 < n →
      ‖complexFreeZ u.2.1 u.1 n ((u.2.2 : ℂ) + θ * Complex.I) /
        Complex.exp (n * (Gibbs.Bond.pressure u.2.1 u.1 u.2.2 : ℂ))‖ ≤ C * Real.exp (-γ * n) := by
  let J := Metric.closedBall ((Δ,b,z) : RealParams) 1
  have hJ : IsCompact J := isCompact_closedBall _ _
  have hmem : J ∈ 𝓝 (Δ,b,z) := Metric.closedBall_mem_nhds _ one_pos
  have hne : (J ×ˢ {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi}).Nonempty := by
    exact ⟨((Δ,b,z),δ),mem_of_mem_nhds hmem,(abs_of_pos hδ).symm.le,(abs_of_pos hδ).le.trans hπ.le⟩
  obtain ⟨p,_,hmax⟩ := (hJ.prod (compact_frequencies δ)).exists_isMaxOn hne
    edge_continuous.continuousOn
  obtain ⟨C,γ,hC,hγ,hpow⟩ := compact_gap_full hJ hδ
  let B := max (edge p) 1
  have hB : 0 < B := one_pos.trans_le (le_max_right _ _)
  refine ⟨B * C * Real.exp γ, γ, by positivity, hγ, ?_⟩
  filter_upwards [hmem] with x hx
  intro θ h₁ h₂
  have hle : edge (x,θ) ≤ B :=
    (hmax (show (x,θ) ∈ J ×ˢ {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi} from
      ⟨hx,h₁,h₂⟩)).trans (le_max_left _ _)
  rintro (_|n) hn
  · contradiction
  refine (trace_le_power x.2.1 x.1 x.2.2 θ n).trans ?_
  calc
    _ ≤ B * (C * Real.exp (-γ * n)) :=
      mul_le_mul hle (hpow x hx θ h₁ h₂ n)
        (div_nonneg (norm_nonneg _) (pow_nonneg (lambda_pos _ _ _).le _)) hB.le
    _ = _ := by
      rw [mul_assoc (B * C), ← Real.exp_add, Nat.cast_add, Nat.cast_one,
        show γ + -γ * ((n : ℝ) + 1) = -γ * n by ring, mul_assoc]

#print axioms compact_gap_full
#print axioms far_all
end XXZ.AnnalsGibbs.Original.Propagation
end
