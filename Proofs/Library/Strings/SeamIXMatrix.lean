import StringsIX.SeamIXCharge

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

def bias (α : Fin d → ℂ) (i j : Edge d) : ℂ :=
  Complex.exp (α i.2.1 * ((spinZ i.2.2 - spinZ j.2.2 : ℝ) : ℂ))

def untwisted (d : ℕ) (Δ : ℝ) : Square (Edge d) ℂ :=
  Matrix.of fun i j => if i.2.1 = j.2.1 then
    -interaction (Δ:ℂ) i.1 j.1 i.2.2 j.2.2 else 0

def twisted (α : Fin d → ℂ) (Δ : ℝ) : Square (Edge d) ℂ :=
  Matrix.of fun i j => bias α i j * untwisted d Δ i j

theorem plain (Δ : ℝ) (d : ℕ) (R : ℕ) :
    edgeOp (untwisted d Δ) (R+2) = close d Δ (R+2) := by
  ext x u
  have hn : Fin.last (R+1) ≠ (0 : Fin (R+2)) := by
    intro e
    have h := congrArg Fin.val e
    simp at h
  have he : edgeH Δ x.1 u.1 (Fin.last (R+1)) 0 =
      -(Gibbs.Bond.pair 1 Δ 0 (R+2) (R+2-1) 0) x.1 u.1 := by
    rw [Cumulant.physical_edge Δ _ _ _ _ hn]
    rw [show Fin.val (Fin.last (R+1)) = R+2-1 from rfl,Fin.val_zero]
    simp only [Gibbs.Bond.pair,interactionEnergy,one_smul,smul_add,
      Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,Complex.ofReal_mul,
      Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  simp only [edgeOp,Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,
    eval_basisOp,smul_eq_mul]
  rw [close,up,extend,Matrix.blockDiagonal_apply]
  unfold edgeH at he
  have hh := (neg_eq_iff_eq_neg.mpr he).symm
  rw [hh]
  simp only [outside,← interior_iff x u]
  by_cases h : ∀ k ∈ interior R, x.1 k = u.1 k <;>
    simp [h,Matrix.single_apply,ite_and,mul_ite,untwisted,ends] <;> split_ifs <;> simp_all

theorem twisted_sub (α : Fin d → ℂ) (Δ : ℝ) (i j : Edge d) :
    (twisted α Δ - untwisted d Δ) i j =
      (if i.2.1 = j.2.1 then (bias α i j - 1) *
        xxz Δ i.1 j.1 i.2.2 j.2.2 else 0) := by
  rw [Matrix.sub_apply,twisted,of_apply,untwisted,of_apply,xxz_split]
  by_cases he : i.2.1 = j.2.1
  · simp only [he,ite_true]
    split_ifs with ha
    · simp [bias,ha.2]
    ring
  simp [he]

#print axioms plain
#print axioms twisted_sub
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
