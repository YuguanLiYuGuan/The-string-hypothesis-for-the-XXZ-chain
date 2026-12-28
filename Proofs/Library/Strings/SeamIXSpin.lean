import StringsIX.SeamIXMatrix
import StringsIX.JetIXDouble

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

def angle (W : Q.Weights) (A : ℂ) (m : ℕ) (j : Fin (m+1)) :=
  A*W.η*(2*(j.val:ℂ)-m)

theorem at_word (A : ℂ) (W : Q.Weights) (j : Fin (m+1)) (p q : Bool) :
    Fast.leading W A m j (word p (!q)) =
      Complex.exp (angle W A m j * ((spinZ p-spinZ q : ℝ):ℂ)) := by
  rw [Fast.leading,Fast.weight,Fast.weight,← Complex.exp_add]
  have hl : j.val ≤ m := by omega
  congr 1
  cases p <;> cases q <;>
    simp [word,Fast.offset,Fast.off,spinZ,angle,Nat.cast_sub hl] <;> ring

theorem diag_trace (hw : W.s W.η ≠ 0) (C : Block) (v : Pair → ℂ) (p q : Bool) :
    Matrix.trace (diagonal v * C * sectionK W 0 p q) =
      v (word p (!q)) * Matrix.trace (C * sectionK W 0 p q) := by
  rw [ordinary_rank W p q,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
    mul_vecMulVec,trace_vecMulVec,dotProduct_comm (C *ᵥ sing)]
  change (sectionK W 0 p q *ᵥ ((diagonal v * C) *ᵥ sing)) id =
    _ * (sectionK W 0 p q *ᵥ (C *ᵥ sing)) id
  rw [row_K W hw,row_K W hw,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal]
  ring

#print axioms at_word
#print axioms diag_trace
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
