import AFOBondRetained
import AFOExpectation

/-! Section 3.9, steps 3–4. Apply the stabilization result to the normalized
trace used in the denominator replacement. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {N R k d l : ℕ}
open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

open XXZ.AnnalsGibbs.TBA.Bridge.AxPass (respR)
open XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic (retained retained_response)
open XXZ.StringsIX.Resonance.Model (Letter)
open XXZ.StringsIX.Resonance.Opp (transport)
open XXZ.AnnalsGibbs.TBA.Bridge.Division (observable inserted_actual)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {n m : ℕ}
variable {W : Q.Weights} {Δ : ℝ}

theorem observable_retained (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (hn : l+2*k+2 < 1+l+n) :
    iteratedDeriv k (observable z Δ (retained A e f l n)) 0 =
      iteratedDeriv k (fun b : ℂ => mean z Δ
        (centerResponse k (transport (Nat.add_comm l 1) (respR A e f l))) (core _ (l+2*k+1))
        (fun _ => b * (scale Δ : ℂ))) 0 := by
  rw [inserted_actual hW hw hΔ (by omega)]
  exact retained_periodic hW hw hΔ z hn

theorem observable_independent (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (hn : l+2*k+2 < 1+l+n) (hm : l+2*k+2 < 1+l+m) :
    iteratedDeriv k (observable z Δ (retained A e f l n)) 0 =
      iteratedDeriv k (observable z Δ (retained A e f l m)) 0 := by
  rw [inserted_actual hW hw hΔ (by omega),inserted_actual hW hw hΔ (by omega)]
  exact retained_independent hW hw hΔ z hn hm

#print axioms observable_retained
#print axioms observable_independent
end XXZ.StringsIX.FiniteDifference.Bonds
end
