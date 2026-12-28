import Modulus
import Pressure
import Physical
import ZeroGap
import StringsIX.ClusterIXSpectral

/-! Complex field dependence and the spectral gap away from zero frequency.
The two occupations allow interpolation at fields 0 and πi. In the Banach
algebra of continuous maps on the compact frequency set, the spectrum is
controlled by point evaluations (StringsIX.ClusterIXSpectral). Use Mathlib's
Gelfand formula and power bound at fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0) for a single constant independent of the frequency. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

theorem link_interpolation (b Δ w : ℂ) (s t : Triple) :
    link b Δ w s t = ((1 + Complex.exp w) / 2) * link b Δ 0 s t +
      ((1 - Complex.exp w) / 2) * link b Δ (Real.pi * Complex.I) s t := by
  by_cases h : legal s ∧ legal t
  · cases hl : t.2.2 <;> simp [link,h,hl,Complex.exp_sub,Complex.exp_neg,Complex.exp_pi_mul_I] <;> ring
  · simp [link,h]

/-- Interpolation in the fugacity holds in operator norm, with the original
operator defined on L² equivalence classes. -/
theorem oneStep_interpolation (b Δ w : ℂ) :
    oneStep b Δ w = ((1 + Complex.exp w) / 2) • oneStep b Δ 0 +
      ((1 - Complex.exp w) / 2) • oneStep b Δ (Real.pi * Complex.I) := by
  let c := (1 + Complex.exp w) / 2
  let d := (1 - Complex.exp w) / 2
  let p := (Real.pi : ℂ) * Complex.I
  apply ContinuousLinearMap.ext
  intro F
  change oneStep b Δ w F = c • oneStep b Δ 0 F + d • oneStep b Δ p F
  apply Lp.ext
  filter_upwards [oneStep_ae b Δ w F,
    Lp.coeFn_add (c • oneStep b Δ 0 F) (d • oneStep b Δ p F),
    Lp.coeFn_smul c (oneStep b Δ 0 F), Lp.coeFn_smul d (oneStep b Δ p F),
    oneStep_ae b Δ 0 F, oneStep_ae b Δ p F, row_integrable b Δ 0 (Lp.memLp F),
    row_integrable b Δ p (Lp.memLp F)] with s hs ha hc hd h0 hp hi hj
  rw [hs, ha, Pi.add_apply, hc, hd, Pi.smul_apply, Pi.smul_apply, h0, hp,
    row, row, row, smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul c) (hj.const_mul d)]
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  dsimp only
  rw [link_interpolation b Δ w, add_mul, mul_assoc, mul_assoc]

theorem oneStep_analytic_field (b Δ w : ℂ) : AnalyticAt ℂ (oneStep b Δ) w := by
  have he : oneStep b Δ = fun t : ℂ =>
      ((1 + Complex.exp t) / 2) • oneStep b Δ 0 +
      ((1 - Complex.exp t) / 2) • oneStep b Δ (Real.pi * Complex.I) :=
    funext (oneStep_interpolation b Δ)
  rw [he]
  fun_prop

theorem tilt_analytic (b Δ z θ : ℝ) : AnalyticAt ℝ (tilt b Δ z) θ := by
  let w : ℝ → ℂ := fun t => z + t * Complex.I
  have hw : AnalyticAt ℝ w θ :=
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt θ).mul analyticAt_const)
  have h : AnalyticAt ℝ (oneStep b Δ) (w θ) :=
    (oneStep_analytic_field b Δ (w θ)).restrictScalars
  exact h.comp hw

theorem tilt_continuous (b Δ z : ℝ) : Continuous (tilt b Δ z) :=
  continuous_iff_continuousAt.mpr fun θ => (tilt_analytic b Δ z θ).continuousAt

/-- Pointwise strict spectral bounds on a compact parameter set give
one strict bound and a power estimate for the entire family. The empty
parameter set is allowed. -/
theorem compact_power_bound {ι A : Type*} [TopologicalSpace ι] [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {K : Set ι} (hK : IsCompact K)
    {f : ι → A} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    (hg : ∀ t ∈ K, spectralRadius ℂ (f t) < ENNReal.ofReal r) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < r ∧ ∀ t ∈ K,
      spectralRadius ℂ (f t) < ENNReal.ofReal q ∧ ∀ n : ℕ, ‖f t ^ n‖ ≤ C * q ^ n := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : C(K,A) := ⟨fun t => f t, hf.comp continuous_subtype_val⟩
  have hF : spectralRadius ℂ F < ENNReal.ofReal r := by
    by_cases hn : (spectrum ℂ F).Nonempty
    · obtain ⟨μ,hm,hμ⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hn
      obtain ⟨t,ht⟩ := Gibbs.Centered.Cluster.spectrum_point F hm
      rw [← hμ]
      refine lt_of_le_of_lt ?_ (hg t t.property)
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (F t)) => (‖z‖₊ : ENNReal)) μ ht
    · rw [spectralRadius_eq_of_unital, Set.not_nonempty_iff_eq_empty.mp hn]
      simpa using ENNReal.ofReal_pos.mpr hr
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_ofReal_iff hr] at hF
  obtain ⟨q,hq,hqr⟩ := exists_between hF
  have hq0 := (gelfandRadius_nonneg F).trans_lt hq
  obtain ⟨C,hC,hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt F hq
  refine ⟨C,q,hC,hq0,hqr,fun t ht => ?_⟩
  have hpt (n : ℕ) : ‖f t ^ n‖ ≤ ‖F ^ n‖ := by
    have h := (F ^ n).norm_coe_le_norm ⟨t,ht⟩
    rw [ContinuousMap.pow_apply] at h
    exact h
  refine ⟨?_,fun n => (hpt n).trans (hpow n)⟩
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_ofReal_iff hq0]
  exact (gelfandRadius_le_of_norm_pow_le 1 fun n => by rw [one_mul]; exact hpt n).trans_lt hq

theorem compact_frequencies (δ : ℝ) : IsCompact {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi} := by
  refine (isCompact_Icc (a := -Real.pi) (b := Real.pi)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)) ?_
  exact fun θ hθ => abs_le.mp hθ.2

/-- The constants depend on b, Δ, z, δ and r, but work for every power
and both signs of θ. -/
theorem uniform_tilt_gap (b Δ z : ℝ) {r : ℝ} (hr : 0 < r)
    (hg : ∀ θ : ℝ, 0 < |θ| → |θ| ≤ Real.pi →
      spectralRadius ℂ (tilt b Δ z θ) < ENNReal.ofReal r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < r ∧ ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      spectralRadius ℂ (tilt b Δ z θ) < ENNReal.ofReal q ∧
      ∀ n : ℕ, ‖tilt b Δ z θ ^ n‖ ≤ C * q ^ n := by
  obtain ⟨C,q,hC,hq,hqr,h⟩ := compact_power_bound (compact_frequencies δ)
    (tilt_continuous b Δ z) hr (fun θ hθ => hg θ (hδ.trans_le hθ.1) hθ.2)
  exact ⟨C,q,hC,hq,hqr,fun θ h₁ h₂ => h θ ⟨h₁,h₂⟩⟩

theorem uniform_tilt_decay (b Δ z : ℝ) {r : ℝ} (hr : 0 < r)
    (hg : ∀ θ : ℝ, 0 < |θ| → |θ| ≤ Real.pi →
      spectralRadius ℂ (tilt b Δ z θ) < ENNReal.ofReal r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      spectralRadius ℂ (tilt b Δ z θ) < ENNReal.ofReal (r * Real.exp (-γ)) ∧
      ∀ n : ℕ, ‖tilt b Δ z θ ^ n‖ / r ^ n ≤ C * Real.exp (-γ * n) := by
  obtain ⟨C,q,hC,hq,hqr,h⟩ := uniform_tilt_gap b Δ z hr hg hδ
  have hq' := div_pos hq hr
  refine ⟨C,-Real.log (q/r),hC,neg_pos.mpr (Real.log_neg hq' ((div_lt_one hr).mpr hqr)),
    fun θ h₁ h₂ => ⟨?_,fun n => ?_⟩⟩
  · rw [neg_neg,Real.exp_log hq',mul_div_cancel₀ _ hr.ne']
    exact (h θ h₁ h₂).1
  · rw [neg_neg,mul_comm (Real.log (q/r)),Real.exp_nat_mul,Real.exp_log hq',div_pow,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((h θ h₁ h₂).2 n) (by positivity)

/-- The two coupling cases use distinct pointwise spectral proofs. In
particular, no accessibility hypothesis is needed at b = 0. -/
theorem uniform_tilt_physical (b Δ z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      spectralRadius ℂ (tilt b Δ z θ) <
        ENNReal.ofReal (lambda b Δ z * Real.exp (-γ)) ∧
      ∀ n : ℕ, ‖tilt b Δ z θ ^ n‖ / lambda b Δ z ^ n ≤ C * Real.exp (-γ * n) := by
  have hr := lambda_pos b Δ z
  have hg (θ : ℝ) (hθ : 0 < |θ|) (ht : |θ| ≤ Real.pi) :
      spectralRadius ℂ (tilt b Δ z θ) < ENNReal.ofReal (lambda b Δ z) := by
    by_cases hb : b = 0
    · subst b
      exact twist_gap_zero Δ z hθ ht
    · exact twist_gap_nonzero hb Δ z hθ ht
  exact uniform_tilt_decay b Δ z hr hg hδ

end XXZ.AnnalsGibbs.Original
end
