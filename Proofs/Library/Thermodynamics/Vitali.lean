import Mathlib

/-! A uniform bound at one strictly larger exponent suffices. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace XXZ.Step70
theorem vitali {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {p q C : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p < q) (hq : q ≠ ∞)
    (hC : C ≠ ∞) (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : ∀ n, eLpNorm (f n) q μ ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    MemLp g p μ ∧ Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  have hp' := (hpq.trans_le le_top).ne
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  let t := 1/p.toReal - 1/q.toReal
  have ht0 : 0 < t := sub_pos.mpr (one_div_lt_one_div_of_lt hp0
    ((ENNReal.toReal_lt_toReal hp' hq).mpr hpq))
  have hu : UniformIntegrable f p μ := by
    constructor
    · apply unifIntegrable_iff.mpr
      intro ε hε
      have he := ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC ht0
      obtain ⟨δ,hδ,hle⟩ := ENNReal.nhds_zero_basis_Iic.mem_iff.mp (he.eventually (gt_mem_nhds hε))
      refine ⟨δ,hδ,?_⟩
      intro n s hs
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le ((hm n).restrict (s:=s))
      rw [Measure.restrict_apply_univ] at h
      refine h.trans ((mul_le_mul_left (le_trans (eLpNorm_mono_measure _ (Measure.restrict_le_self))
        (hb n)) _).trans ?_)
      exact (show C * μ s ^ t < ε from hle hs).le
    · apply lt_of_le_of_lt (b:=C * (μ univ) ^ t)
      · apply iSup_le
        intro n
        apply (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le (hm n)).trans
        exact mul_le_mul_left (hb n) _
      exact ENNReal.mul_lt_top hC.lt_top (ENNReal.rpow_lt_top_of_nonneg ht0.le (measure_ne_top _ _))
  have hg := hu.memLp_of_ae_tendsto ht
  exact ⟨hg,tendsto_Lp_finite_of_tendsto_ae hp hp' hm hg hu.unifIntegrable ht⟩
end XXZ.Step70

