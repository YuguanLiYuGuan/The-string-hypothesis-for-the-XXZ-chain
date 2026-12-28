import AFODot
import AFOExpectation

set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Matrix Finset Product Gibbs Gibbs.Bond Gibbs.Centered Metric Filter
open Distinct.ColumnTrace.Charge.Grid
open StringsIX.Resonance StringsIX.Resonance.Model
open AxPass.Periodic Annals55.Truncation
open scoped Matrix.Norms.L2Operator Topology Real
variable {L : ℕ} {z Δ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}

open Step61.Site.Fusion.Spin.Pass (Bits words)
open StringsIX.Resonance.Opp (chainK wordSite chainError)
open AxPass
set_option maxHeartbeats 680000
open StringsIX.FiniteDifference StringsIX.FiniteDifference.Bonds
variable {W : Q.Weights} {u : ℂ} {m : ℕ}


theorem observable_rot (hW : Distinct.ColumnTrace.Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hL : 2 ≤ L) (z : ℝ) (k : ℕ) (X : Product.Physical L) :
    observable z Δ (translateSites L k X) = observable z Δ X := by
  rw [inserted_actual hW hw hΔ hL, inserted_actual hW hw hΔ hL,
    translate_inserted hW hw hΔ k z X hL]

theorem observable_sum (z Δ : ℝ) (X : Fin L → Product.Physical L) (t : ℂ) :
    observable z Δ (∑ i, X i) t = ∑ i, observable z Δ (X i) t := by
  simp only [observable,amp,Centered.mean, Finset.mul_sum,Matrix.trace_sum, Finset.sum_div]

theorem dot_single (hW : Distinct.ColumnTrace.Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) {l n : ℕ} (hL : 2 ≤ 1+l+n) (z : ℝ)
    (hs : StringsIX.Returns.Smooth H) (k : ℕ) :
    1 / ((1+l+n:ℕ):ℂ) * iteratedDeriv k (observable z Δ (dot H (1+l+n))) 0 =
      iteratedDeriv k (observable z Δ (term H l n)) 0 := by
  have h : observable z Δ (dot H (1+l+n)) =
      fun b => ((1+l+n:ℕ):ℂ) * observable z Δ (term H l n) b := by
    funext b
    rw [dot_decomp hs,observable_sum]
    simp only [observable_rot hW hw hΔ hL,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hu : ((1+l+n:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show 1+l+n ≠ 0 by omega)
  rw [h, iteratedDeriv_const_mul_field, one_div,inv_mul_cancel_left₀ hu]

abbrev localRow (W : Q.Weights) (m : ℕ) (u : ℂ) := localF W.s m W.η (AxisPair.par W m u)

theorem pass_single (hW : Distinct.ColumnTrace.Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) {l n : ℕ} (hL : 2 ≤ 1+l+n) (z : ℝ) (u : ℂ) (m k : ℕ) :
    1 / ((1+l+n:ℕ):ℂ) * iteratedDeriv k
      (observable z Δ (deriv (Steps.passP W m (1+l+n) u) 0)) 0 =
      iteratedDeriv k (observable z Δ (term (localRow W m u) l n)) 0 := by
  have hs : StringsIX.Returns.Smooth (localRow W m u) := fun a i j =>
    (PairAxis.localF_analytic (f:=W.s) (fun x => Differentiable.analyticAt
      (fun t => (W.deriv t).differentiableAt : Differentiable ℂ W.s) x)
      m W.η (AxisPair.par W m u) a i j).differentiableAt
  rw [show Steps.passP W m (1+l+n) u = row (localRow W m u) (1+l+n) from
    funext (Steps.passP_pass W m _ u),(row_deriv hs _).deriv]
  exact dot_single hW hw hΔ hL z hs k

#print axioms pass_single
end XXZ.AnnalsGibbs.TBA.Bridge.Division
