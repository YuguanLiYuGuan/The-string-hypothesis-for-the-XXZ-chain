import StringsIX.ProjIXExchange

/-! Matrix element of the rotated finite network. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix
open scoped Kronecker
set_option maxHeartbeats 820000
variable {n R : ℕ} {I H T 𝕜 : Type} [CommSemiring 𝕜]
variable [Fintype I] [Fintype H] [Fintype T] [DecidableEq I] [DecidableEq H] [DecidableEq T]

omit [Fintype H] [DecidableEq H] [Fintype T] [DecidableEq T] in
theorem rotated_apply (z : I → 𝕜) (F : I → I → Square H 𝕜) (P : Fin n → Gate I T 𝕜)
    (i j : H) (x y : Fin n → T) :
    rotated z F P (i,x) (j,y) =
      closeSite z F (direct (fun k => Matrix.of (fun a d => P k a d (x k) (y k)))) i j := by
  rw [rotated,expand_direct (fun k => Matrix.of (fun a d => P k a d (x k) (y k)))]
  simp only [closeSite,Matrix.sum_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul,
    tensor,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ac_rfl

#print axioms rotated_apply
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
end
