import StringsIX.SeamIXSpin
import StringsIX.JetIXValue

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
variable {α : Fin d → ℂ} {A B U V : JointOp d} {r s : ℝ}

open Fast

theorem trace_bias (A : ℂ) (hw : W.s W.η ≠ 0) (he : W.c W.η = Δ)
    (i j : Edge (m+1)) :
    2*W.s W.η * Matrix.trace
        ((Fast.top W A m i.2.1 j.2.1 - delta i.2.1 j.2.1 • (1:Block)) *
          dot (fun a => sectionK W a i.1 j.1) * sectionK W 0 i.2.2 j.2.2) =
      (twisted (angle W A m) Δ - untwisted (m+1) Δ) i j := by
  rw [twisted_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.trace_sub,Fast.top,diag_trace hw,
    smul_mul_assoc,Matrix.one_mul,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
  have h := local_bond W hw i.1 j.1 i.2.2 j.2.2
  rw [he] at h
  by_cases e : i.2.1 = j.2.1
  · simp only [e,delta,ite_true,at_word,bias,←h]
    ring
  · simp [e,delta]

theorem change_lim {A : ℂ} (ha : A ≠ 0) (he : W.s = Q.Generic.ABA.Limit.s A)
    (j k : Fin (m+1)) :
    Tendsto (fun r => dot (changeBlock W (along A r) j k)) atTop (𝓝 0) := by
  have h (r : ℝ) : dot (changeBlock W (along A r) j k) =
      dot (fun a => sectionB W (along A r) a j k) := by
    ext x u
    simp only [dot,of_apply,changeBlock,Matrix.sub_apply]
    rw [deriv_sub_const]
  simp only [h]
  exact block_first ha he j k

#print axioms trace_bias
#print axioms change_lim
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
