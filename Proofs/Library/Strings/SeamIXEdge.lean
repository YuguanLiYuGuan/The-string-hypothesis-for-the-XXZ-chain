import StringsIX.SeamIXMatrix
import StringsIX.SeamIXProduct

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

theorem basis_id (i j : Edge d) (hij : i.2.1 = j.2.1) (w : Fin d → ℂ) :
    ∀ᶠ R in atTop,
      atom (unitAt false 0 i.2.2 j.2.2) (unitAt true 0 i.1 j.1)
        (diagonal (fun k => if k = i.2.1 then w k else 0)) R =
        (w i.2.1 • basisOp i j) R := by
  filter_upwards [opposite_sides (side_site false 0 i.2.2 j.2.2) (side_site true 0 i.1 j.1)]
    with R h
  ext x y
  rw [atom,h.eq,entry,Pi.smul_apply,Matrix.smul_apply,basisOp,entry]
  simp only [unitAt,site,ite_false,ite_true,Nat.sub_zero,diagonal_apply,Matrix.single_apply,←hij]
  by_cases hx : x.2 = i.2.1 <;> by_cases hy : y.2 = i.2.1 <;>
    simp [hx,hy,Ne.symm,mul_comm]

theorem basis_pair (α : Fin d → ℂ) (i j : Edge d) (hij : i.2.1 = j.2.1) :
    Related α (bias α i j • basisOp i j) (basisOp i j) := by
  let w : Fin d → ℂ := fun k =>
    Complex.exp (α k * ((spinZ i.2.2 - spinZ j.2.2 : ℝ) : ℂ))
  refine (Related.elem _ _ _ (fun k => if k = i.2.1 then 1 else 0)
    (side_site false 0 i.2.2 j.2.2) (side_site true 0 i.1 j.1)
    (grade_site 0 i.2.2 j.2.2)).congr ?_ ?_
  · rw [show scale α (spinZ i.2.2 - spinZ j.2.2) (fun k => if k = i.2.1 then 1 else 0) =
        (fun k => if k = i.2.1 then w k else 0) by
      funext k
      simp [scale,w,mul_ite]]
    exact basis_id i j hij w
  simpa only [one_smul] using basis_id i j hij (fun _ => 1)

theorem edge_pair (α : Fin d → ℂ) (Δ : ℝ) :
    Related α (edgeOp (twisted α Δ)) (edgeOp (untwisted d Δ)) := by
  unfold edgeOp
  refine related_sum _ _ _ (fun i _ => related_sum _ _ _ fun j _ => ?_)
  by_cases h : i.2.1 = j.2.1
  · rw [twisted,of_apply,mul_comm,←smul_smul]
    exact (basis_pair α i j h).smul _
  simpa [twisted,untwisted,h] using related_zero α

#print axioms basis_pair
#print axioms edge_pair
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
