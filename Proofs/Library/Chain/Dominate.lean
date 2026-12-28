import Germ

/-! At a nonreal field w the transfer operator is the twist of the
operator at Re w. Its strict spectral bound passes to the continued
eigenvalue. Centering by w/2 subtracts the same real number on both sides. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter
open scoped Topology

theorem AnalyticBranch.dominates {b Δ z : ℝ} {t : ℂ → ℂ} {P : ℂ → (H →L[ℂ] H)}
    (h : AnalyticBranch (oneStep b Δ) (z : ℂ) (lambda b Δ z) (leftEnd b z) rightEnd t P)
    (hreal : ∀ᶠ x : ℝ in 𝓝 z, t x = (lambda b Δ x : ℂ)) :
    ∀ᶠ w in 𝓝 (z : ℂ), w.im ≠ 0 →
      (Complex.log (t w) - w/2).re <
        (Complex.log (t (w.re : ℂ)) - (w.re : ℂ)/2).re := by
  have hπ : |(z : ℂ).im| < Real.pi := by simpa using Real.pi_pos
  have hr : Tendsto Complex.re (𝓝 (z : ℂ)) (𝓝 z) := Complex.continuous_re.continuousAt
  filter_upwards [h.near, hr.eventually hreal,
    Complex.continuous_im.abs.continuousAt.eventually (gt_mem_nhds hπ)] with w hw he hi
  intro hn
  have hg := twist_gap b Δ w.re (abs_pos.mpr hn) hi.le
  rw [tilt, Complex.re_add_im] at hg
  have hp : leftEnd b z (P w rightEnd) ≠ 0 := hw.2.nonzero
  have hv : Module.End.HasEigenvector (oneStep b Δ w : Module.End ℂ H) (t w) (P w rightEnd) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (projected_vectors hw.1 hw.2).2.1,
      fun hz => hp (by rw [hz,map_zero])⟩
  have hs : t w ∈ spectrum ℂ (oneStep b Δ w) := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector hv).mem_spectrum
  have hu : ENNReal.ofReal ‖t w‖ ≤ spectralRadius ℂ (oneStep b Δ w) := by
    rw [spectralRadius_eq_of_unital]
    refine le_iSup₂_of_le (t w) hs ?_
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
  have hm := (ENNReal.ofReal_lt_ofReal_iff (lambda_pos b Δ w.re)).mp (hu.trans_lt hg)
  simp only [he, Complex.sub_re, Complex.log_re, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.norm_real, Real.norm_of_nonneg (lambda_pos b Δ w.re).le]
  exact sub_lt_sub_right (Real.log_lt_log (norm_pos_iff.mpr hw.1) hm) _

end XXZ.AnnalsGibbs.Original
