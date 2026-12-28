import AFOJets
import AFOBulkJet
import AFOBondMiddle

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

open StringsIX
open StringsIX.Resonance.Opp (diffF transport)
open Gibbs.Centered.Cluster
variable {W : Q.Weights} {d l n k : ℕ}

open StringsIX.FiniteDifference.Bonds (middle_observable)
variable (hW : Distinct.ColumnTrace.Physical W) (hw : W.s W.η ≠ 0)
  (hΔ : W.c W.η = Δ)
include hW hw hΔ

theorem telescope (z : ℝ) (F : (j : ℕ) → Product.Physical (j+1))
    (hd : k ≤ d) (hn : l+2*k+2 < 1+l+n) :
    middleSum z Δ k d l F = jet z Δ k (pad n (F l)) := by
  have hi (j m : ℕ) (hj : j+2*k+2 < 1+j+m) :
      iteratedDeriv k (middleMean z Δ d (diffF F) j) 0 =
        jet z Δ k (pad m (diffF F j)) :=
    middle_observable hW hw hΔ z (diffF F) hd hj
  unfold middleSum
  induction l generalizing n with
  | zero =>
    rw [sum_range_one, hi 0 n hn,Opp.diffF_zero]
  | succ l ih =>
    rw [sum_range_succ, hi _ n hn, jet_succ, ih (n:=n+1) (by omega)]
    abel

theorem retention [Nonempty ι] {B K δ γ : ℝ} (hb : Bulk H e f 0 z Δ B K δ)
    (hg : 0 < γ) (k : ℕ) :
    Tendsto (fun L : ℕ => jet z Δ k (retained H e f (width γ k L)
        (L - width γ k L - 1))) atTop
      (𝓝 (iteratedDeriv k (fun b => centreR H e f b z Δ) 0)) := by
  refine (middle_limit hb hg k).congr' ?_
  filter_upwards [cutoff hg k] with L hl
  dsimp only at hl
  rw [retained_response]
  exact telescope hW hw hΔ z _ (Nat.le_add_left _ _) (by omega)

end XXZ.AnnalsGibbs.TBA.Bridge.Division
