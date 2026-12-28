import AFOFreeDisk
import Bridge.Column

set_option autoImplicit false
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Pressure
open Finset Matrix Metric Filter
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 800000
variable {L : ℕ} {Δ : ℝ}

open XXZ.AnnalsGibbs.Distinct.ColumnTrace (Physical)
open XXZ.Bethe
variable {W : Q.Weights}

theorem opening_cost (z Δ : ℝ) (k : ℕ) (hL : 2 ≤ L) :
    ‖values (finite z Δ L) k - values (openPressure z Δ L) k‖ ≤
      (k.factorial * constant Δ k) / L := by
  obtain ⟨hp,hf⟩ := regular z Δ hL
  have cost := div_le_div_of_nonneg_right (derivative_bound z Δ hL k)
    (Nat.cast_nonneg L : (0:ℝ) ≤ L)
  have eq1 : finite z Δ L = fun b =>
      (↑(periodicLog z Δ L b / L + b * Δ) : ℂ) := by
    funext b; simp only [finite,periodicLog,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_mul]
  have eq2 : openPressure z Δ L = fun b : ℝ =>
      (↑(freeLog b z Δ L / L + b * Δ) : ℂ) := by
    funext b; simp only [openPressure,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_mul]
  have h : AnalyticAt ℝ (fun b : ℝ => b * Δ) 0 := analyticAt_id.mul analyticAt_const
  rw [eq1,eq2,values,values,TBA.Bridge.iteratedDeriv_ofReal,TBA.Bridge.iteratedDeriv_ofReal,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    iteratedDeriv_fun_add (hp.contDiffAt.div_const _) h.contDiffAt,
    iteratedDeriv_fun_add (hf.contDiffAt.div_const _) h.contDiffAt,
    add_sub_add_right_eq_sub,iteratedDeriv_div_const,iteratedDeriv_div_const,
    ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  exact cost

theorem free_jet_limit (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ) (z : ℝ) (k : ℕ) :
    Tendsto (fun L => values (openPressure z Δ L) k) atTop (𝓝 (coefficient hW hw z k)) := by
  have hz : Tendsto (fun L : ℕ => k.factorial * constant Δ k / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop 2, eventually_gt_atTop k, hz.eventually (gt_mem_nhds he)]
    with L hL hk hε
  rw [dist_comm, dist_eq_norm, ← periodic_exact hW hw hΔ z hL hk]
  exact lt_of_le_of_lt (opening_cost z Δ k hL) hε

#print axioms free_jet_limit
end XXZ.StringsIX.FiniteDifference.Pressure
