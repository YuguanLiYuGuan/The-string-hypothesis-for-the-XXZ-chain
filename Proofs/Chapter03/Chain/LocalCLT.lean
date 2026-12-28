import FourierLimit
import CLTSummary
import MassVariance
import VarianceLimit

/-! The original free-end local limit at the varying saddle point,
and comparison with arbitrary boundary fields or a periodic twist. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
open Gibbs.Bond

theorem gibbs_variance (b Δ z : ℝ) :
    Tendsto (fun n : ℕ => massVariance b Δ z n / n) atTop
      (𝓝 (deriv (deriv (pressure b Δ)) z)) ∧
    0 < deriv (deriv (pressure b Δ)) z := by
  obtain ⟨p,A,h⟩ := complex_expansion b Δ z
  have hl := h.variance_limit
  simp_rw [massVariance_eq_logDeriv,h.curvature_eq] at hl
  have hc (n : ℕ) : (massVariance b Δ z n : ℂ) / n =
      ((massVariance b Δ z n / n : ℝ) : ℂ) := by simp
  simp_rw [hc] at hl
  exact ⟨(Complex.continuous_re.tendsto _).comp hl,pressure_curvature b Δ z⟩

theorem gibbs_local_clt (b Δ gL gR φ : ℝ) (periodic : Bool)
    {M : ℕ → ℕ} {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hM : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 ν)) :
    LocalCLT b Δ gL gR φ periodic M ν :=
  local_clt_of_limit b Δ gL gR φ periodic hν hν' hM (fun hZ hd => free_local_limit b Δ hZ hd)

end XXZ.AnnalsGibbs.Original
