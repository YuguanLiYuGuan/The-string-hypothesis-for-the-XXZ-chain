import AFOBondMiddle

/-! Section 3.9. At a fixed truncation l of the projected response the
open-chain derivatives are eventually constant. This is a statement
before the truncation itself tends to infinity. -/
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
open Filter XXZ.StringsIX.TraceLimit
open scoped Topology

theorem retained_middle (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (hd : k ≤ d) (hn : l+2*k+2 < 1+l+n) :
    iteratedDeriv k (fun t : ℝ => Gibbs.Centered.mean (freeExponent t z Δ (d+(l+1)+d))
      (middle (respR A e f) l (d+(l+1)+d))) 0 =
    iteratedDeriv k (observable z Δ (retained A e f l n)) 0 := by
  rw [retained_response]
  exact middle_observable hW hw hΔ z (respR A e f) hd hn

theorem retained_free_limit (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (hn : l+2*k+2 < 1+l+n) :
    Tendsto (fun d : ℕ => iteratedDeriv k (fun t : ℝ =>
      Gibbs.Centered.mean (freeExponent t z Δ (d+(l+1)+d))
        (middle (respR A e f) l (d+(l+1)+d))) 0)
      atTop (𝓝 (iteratedDeriv k (observable z Δ (retained A e f l n)) 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with d hd
  exact (retained_middle hW hw hΔ z hd hn).symm

#print axioms retained_middle
#print axioms retained_free_limit
end XXZ.StringsIX.FiniteDifference.Bonds
end
