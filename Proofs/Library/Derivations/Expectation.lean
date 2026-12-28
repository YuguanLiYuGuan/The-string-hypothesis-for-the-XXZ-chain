import AFOColumnLimit
import ProofBondStable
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

open StringsIX FiniteDifference
open Distinct.ColumnTrace.Charge
open Bethe
variable {W : Q.Weights}

theorem average_trace (z : ℝ) (X : Product.Physical L) :
    expected z X = ((Cumulant.spinSum z:ℂ)^L)⁻¹ *
       Matrix.trace (Highest.tilt L z * X) := by
  simp only [expected, Cumulant.law_entry, Highest.tilt, basic_weights, Matrix.trace,
    Matrix.diag_apply, Matrix.diagonal_mul, Finset.mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem coe_spin (z : ℝ) (L : ℕ) :
    (Cumulant.spinSum z:ℂ)^L = QtmClose.Expansion.character z ^ L := by
  have h := average_trace (L:=L) z 1
  have his : expected z (1:Product.Physical L) = 1 := by
    simp [expected, ← Complex.ofReal_sum,Cumulant.law_sum]
  rw [his,mul_one,PairCol.tilt_trace] at h
  have hu := pow_ne_zero L (Complex.ofReal_ne_zero.mpr (Cumulant.spinSum_pos z).ne')
  have eq := congrArg (fun t : ℂ => (Cumulant.spinSum z:ℂ)^L * t) h
  simpa only [mul_one, mul_inv_cancel_left₀ hu] using eq

theorem inserted_actual (hW : Distinct.ColumnTrace.Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hL : 2 ≤ L) (z : ℝ) (X : Product.Physical L) :
    observable z Δ X = Bonds.inserted W z X := by
  funext b
  have hu : Commute (NormedSpace.exp (b • (ordinaryJ W : Product.Physical L)))
      (Highest.tilt L z) := by
    rw [Highest.tilt,basic_weights,← gibbs_diag]
    exact ((commute_basic W z L).smul_left b).exp
  unfold observable Bonds.inserted evaluate amp
  rw [gen, ← Cumulant.generator_eq hW hw hΔ hL, mul_one, ← PairCol.trace_mean,
    ← PairCol.trace_mean, average_trace, average_trace, coe_spin z L,
    ← Matrix.mul_assoc, ← hu.eq, Matrix.mul_assoc, Matrix.trace_mul_comm (NormedSpace.exp _), Matrix.mul_assoc]
end XXZ.AnnalsGibbs.TBA.Bridge.Division
