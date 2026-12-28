import AFOFreeTail
import AFOFreeJet
import StringsIX.EnergyIXTrace

/-! Recover (3.19) I from convergence for open chains and the bounded cost of the cut. -/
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

theorem free_series (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ) (z : ℝ) :
    HasFPowerSeriesAt (limit z Δ) (series (coefficient hW hw z)) 0 := by
  refine of_jet_limit (free_jet_limit hW hw hΔ z) (fun b => ?_) (open_tail z Δ)
  have hh := (free_pressure b Δ z).ofReal
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, openPressure, limit] using
    hh.add_const ((b:ℂ)*Δ)

/-- Even k = 0 is included. The constant term is the logarithm of the one-site partition function. -/
theorem column_I (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (k : ℕ) :
    coefficient hW hw z k =
      iteratedDeriv k (fun b => (pressure b Δ z : ℂ) + (b:ℂ) * Δ) 0 :=
  (derivative_of_series (free_series hW hw hΔ z) k).symm

#print axioms column_I
end XXZ.StringsIX.FiniteDifference.Pressure

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Distinct.ColumnTrace XXZ.Bethe
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant (leading leading_zero leading_analytic spinSum spinSum_pos)
open XXZ.StringsIX.FiniteDifference.Pressure

theorem cumulant_via_cut {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0)
    {Δ : ℝ} (hΔ : W.c W.η = Δ) (z : ℝ) (n : ℕ) :
    Taylor.mixed n (fun β : Fin n → ℂ => Complex.log (leading hW hw z n β)) =
      ((iteratedDeriv n (fun b => Chain.press Δ b z + b * Δ) 0 : ℝ) : ℂ) := by
  have ha : AnalyticAt ℂ (fun β : Fin n → ℂ => Complex.log (leading hW hw z n β)) 0 :=
    (leading_analytic hW hw z n).clog (by rw [leading_zero]; exact Complex.ofReal_mem_slitPlane.2 (spinSum_pos z))
  rw [mixed_eq ha]
  refine (column_I hW hw hΔ z n).trans ?_
  have e : (fun b : ℝ => (Gibbs.Bond.pressure b Δ z : ℂ) + (b:ℂ) * Δ) =
      fun b => ((Chain.press Δ b z + b * Δ : ℝ) : ℂ) := by
    funext b; rw [press_eq]; push_cast; rfl
  rw [e, iteratedDeriv_ofReal]

#print axioms cumulant_via_cut
end XXZ.AnnalsGibbs.TBA.Bridge
