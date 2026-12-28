import LegalSpace
import ZeroEnds

/-! Direct statements on the paper's Hilbert space with restricted measure. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology Classical
namespace XXZ.AnnalsGibbs.Original

theorem legal_radius (b Δ z : ℝ) :
    spectralRadius ℂ (legalStep b Δ z) = ENNReal.ofReal (lambda b Δ z) :=
  (legalStep_spectralRadius _ _ _).trans (radius_complex _ _ _)

theorem legal_principal (b Δ z : ℝ) :
    ∃ v : LegalH, v ≠ 0 ∧ legalStep b Δ z v = (lambda b Δ z : ℂ) • v ∧
      (∀ μ : ℂ, ∀ x : LegalH, x ≠ 0 → legalStep b Δ z x = μ • x →
        lambda b Δ z ≤ ‖μ‖ → μ = (lambda b Δ z : ℂ) ∧ ∃ c : ℂ, x = c • v) ∧
      ∀ x y : LegalH, x ≠ 0 → legalStep b Δ z x = (lambda b Δ z : ℂ) • x →
        legalStep b Δ z y ≠ (lambda b Δ z : ℂ) • y + x := by
  obtain ⟨u,ψ,⟨hu,_,hψ,_,_,_⟩,_,he,hj⟩ := perron_gap b Δ z
  have hn : (lambda b Δ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambda_pos _ _ _).ne'
  have hr : extendLegal (restrictLegal u) = u := by
    have h := oneStep_extend_restrict b Δ z u
    rw [hu,map_smul,map_smul] at h
    exact smul_right_injective _ hn h
  have h0 : restrictLegal u ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hr
    rw [← hr,map_zero] at hψ
    exact zero_ne_one hψ
  have hx {x : LegalH} (h : x ≠ 0) : extendLegal x ≠ 0 :=
    fun hh => h (extendLegal.injective (hh.trans (map_zero _).symm))
  refine ⟨restrictLegal u,h0,by rw [restrictLegal_step,hu,map_smul],?_,?_⟩
  · intro μ x h hμ hm
    obtain ⟨hc,hd⟩ := he μ _ (hx h) ((extendLegal_eigen_iff _ _ _ _ _).mpr hμ) hm
    refine ⟨hc, ψ (extendLegal x), ?_⟩
    simpa only [restrict_extend,map_smul] using congrArg restrictLegal hd
  · intro x y h hμ hy
    apply hj _ (extendLegal y) (hx h) ((extendLegal_eigen_iff _ _ _ _ _).mpr hμ)
    rw [← extendLegal_step,hy,map_add,map_smul]

theorem legal_power_bound (b Δ w : ℂ) (n : ℕ) :
    ‖legalStep b Δ w ^ n‖ ≤ ‖oneStep b Δ w ^ n‖ := by
  have h (x : LegalH) :
      extendLegal ((legalStep b Δ w ^ n) x) = (oneStep b Δ w ^ n) (extendLegal x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' (oneStep _ _ _),mul_apply_eq_comp,mul_apply_eq_comp,
        extendLegal_step,ih]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← extendLegal.norm_map ((legalStep b Δ w ^ n) x),h, ← extendLegal.norm_map x]
  exact ContinuousLinearMap.le_opNorm _ _

theorem legal_uniform_gap (b Δ z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      spectralRadius ℂ (legalStep b Δ (z + θ * Complex.I)) <
        ENNReal.ofReal (lambda b Δ z * Real.exp (-γ)) ∧
      ∀ n : ℕ, ‖legalStep b Δ (z + θ * Complex.I) ^ n‖ / lambda b Δ z ^ n ≤
        C * Real.exp (-γ * n) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := uniform_tilt_physical b Δ z hδ
  refine ⟨C,γ,hC,hγ,fun θ hθ ht => ?_⟩
  obtain ⟨hs,hb⟩ := h θ hθ ht
  rw [legalStep_spectralRadius]
  exact ⟨hs,fun n => (div_le_div_of_nonneg_right (legal_power_bound _ _ _ n)
    (pow_nonneg (lambda_pos _ _ _).le _)).trans (hb n)⟩

end XXZ.AnnalsGibbs.Original
