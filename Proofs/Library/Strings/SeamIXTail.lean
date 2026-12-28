import StringsIX.SeamIXEdge
import StringsIX.SeamIXTrace
import StringsIX.SeamIXCompare
import StringsIX.EndIXBound

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

namespace Seam
variable {α : Fin d → ℂ} {A B U V : JointOp d} {P Q : ChainOp} {r s : ℝ}

theorem tail (h : BergamaschiChen (linkTemperature b z Δ))
    (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (α : Fin (m+1) → ℂ) :
    Tendsto (fun R => weighted b z Δ (base (m+1) Δ + edgeOp (twisted α Δ))
      (columnWeight z m) R b / relativeTrace W b z Δ R)
      atTop (𝓝 (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)) := by
  have hr : Related α
      ((base (m+1) Δ + edgeOp (twisted α Δ)) - base (m+1) Δ)
      (ordinary W (m+1) - base (m+1) Δ) := by
    rw [add_sub_cancel_left]
    refine (edge_pair α Δ).congr (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Pi.sub_apply,ordinary_base hW hw hΔ _ hn]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact plain Δ _ _
  have ht := equal_limit h (insertion Δ _) (ordinary_insertion hW hw hΔ) hr
    (columnWeight z m) b
  obtain ⟨a,ha,hlim⟩ := relative_limit hW hw hΔ (end_limits h)
  have hu := (ht.div hlim ha).add
    (tendsto_const_nhds (x:=(XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)))
  rw [zero_div,zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' := norm_pos_iff.mp ((lower_pos b z Δ).trans_le (relativeTrace_lower hW hw hΔ b z hn))
  simp only [Pi.div_apply]
  rw [ratio_free,sum_field,sub_div,mul_div_cancel_right₀ _ hn',sub_add_cancel]

theorem extra_split (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hy : Good W d y) (hR : 2 ≤ R) :
    extra W d y R = (base d Δ + edgeOp (perturbation (d:=d) W y + untwisted d Δ) : JointOp d) R := by
  have he := eq_add_of_sub_eq (extra_base hW hw hΔ hy hR)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hR
  rw [he,← plain Δ d n,Pi.add_apply]
  simp only [edgeOp,Matrix.add_apply,add_smul,Finset.sum_add_distrib,Pi.add_apply]
  exact add_comm ..

#print axioms tail
#print axioms extra_split
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
