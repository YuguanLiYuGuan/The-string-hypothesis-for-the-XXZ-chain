import XXZ.FcJetDirection
import Mathlib.Analysis.Complex.AbsMax

/-! Step 65, station §2.3. Cauchy estimate for the first descending
coefficient. We use the open disk only, so the boundary regularity
of a matrix spectral factor is immaterial. -/
noncomputable section
open Filter Set Metric Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step65.Station
open Step37
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R K : ℝ} {d : ℕ} {ζ : ℂ}

theorem coefficient {f b : ℂ → ℂ} (hr : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hk : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ K)
    (hb : AnalyticAt ℂ b 0) (he : ∀ z, f z - f 0 = z^d * b z) :
    ‖b 0‖ ≤ (2*K) / R^d := by
  have h0 := mem_ball_self (x:=(0:ℂ)) hr
  have h (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : AnalyticAt ℂ b z := by
    by_cases heq : z = 0
    · rwa [heq]
    have hh : AnalyticAt ℂ (fun w : ℂ => (f w - f 0) / w^d) z :=
      ((hf z hz).sub analyticAt_const).div (analyticAt_id.pow d) (pow_ne_zero _ heq)
    apply hh.congr
    filter_upwards [eventually_ne_nhds heq] with w hw
    rw [he,mul_div_cancel_left₀ _ (pow_ne_zero _ hw)]
  have hb' (r : ℝ) (h1 : 0 < r) (h2 : r < R) : r^d * ‖b 0‖ ≤ 2*K := by
    rw [mul_comm,←le_div_iff₀ (by positivity)]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball (x:=(0:ℂ)) (r:=r))
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0:ℂ) h1.ne']
      exact fun z hz => (h z (closedBall_subset_ball h2 hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [frontier_ball (0:ℂ) h1.ne',mem_sphere,dist_zero_right] at hz
      rw [le_div_iff₀ (by positivity),mul_comm,←hz,←norm_pow,←norm_mul,←he]
      have : z ∈ ball (0:ℂ) R := by rwa [mem_ball,dist_zero_right,hz]
      linarith [norm_sub_le (f z) (f 0),hk z this,hk 0 h0]
    exact subset_closure (mem_ball_self h1)
  rw [le_div_iff₀ (by positivity),mul_comm]
  have ht : Tendsto (fun r : ℝ => r^d * ‖b 0‖) (𝓝[<] R) (𝓝 (R^d * ‖b 0‖)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow d).mul_const _
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with r hh
  exact hb' r hh.1 hh.2

end XXZ.Step65.Station
end
