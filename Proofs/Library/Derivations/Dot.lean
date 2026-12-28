import AFOCyclic
import AFOBondRotate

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

open StringsIX.FiniteDifference.Bonds

open scoped Fin.NatCast in
theorem cyclic_perm [NeZero L] (k : Fin L) :
    cyclic L k.val = Equiv.addRight k := by
  have h (n : ℕ) (j : Fin L) : cyclic L n j = j + (n:Fin L) := by
    induction n with
    | zero => simp [cyclic]
    | succ n ih =>
      change ((finRotate L)^(n+1)) j = _
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Nat.cast_succ, ← add_assoc]
      exact congrArg (·+1) ih
  ext j
  rw [h]
  simp

theorem dot_decomp (hs : StringsIX.Returns.Smooth H) (l n : ℕ) :
    dot H (1+l+n) = ∑ k : Fin (1+l+n), translateSites _ k.val (term H l n) := by
  let : NeZero (1+l+n) := ⟨by omega⟩
  ext x y
  simp only [dot, ← derC_zero, derC_sum hs, Matrix.sum_apply, site_entry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (wordSite H 0 (Opp.path false x y) k.val).trace =
    term H l n (words (cyclic _ k.val) x) (words (cyclic _ k.val) y)
  rw [cyclic_perm k,rot_site _ _ (by rw [Opp.path_length];exact k.isLt),← rot_path]
  exact zero_site l n _ _

end XXZ.AnnalsGibbs.TBA.Bridge.Division
