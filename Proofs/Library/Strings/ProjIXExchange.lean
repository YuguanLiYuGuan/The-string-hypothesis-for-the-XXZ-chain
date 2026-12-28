import StringsIX.ProjIXGrid

/-! Reverse the order of summation on the finite grid while leaving
one auxiliary site projected onto a specified height. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix
open scoped Kronecker
set_option maxHeartbeats 820000
variable {n R : ℕ} {I H T 𝕜 : Type} [CommSemiring 𝕜]
variable [Fintype I] [Fintype H] [Fintype T] [DecidableEq I] [DecidableEq H] [DecidableEq T]

theorem kron (F : Fin R → Square H 𝕜) (G : Fin R → Square T 𝕜) :
    back (fun i => F i ⊗ₖ G i) = back F ⊗ₖ back G := by
  induction R with
  | zero => simp [back]
  | succ R ih =>
    rw [back_succ,back_succ F,back_succ G,ih (fun i => F i.succ) (fun i => G i.succ),
      mul_kronecker_mul]

def rotated (z : I → 𝕜) (F : I → I → Square H 𝕜) (P : Fin n → Gate I T 𝕜) :=
  ∑ a : Choices n I, closeSite z F (direct (fun i => unitAt (a i))) ⊗ₖ
      tensor (fun i => P i (a i).1 (a i).2)

def top (h : H) : Square (H × T) 𝕜 :=
  Matrix.diagonal fun x => if x.1 = h then 1 else 0

theorem pick (h : H) (F : Square H 𝕜) (G : Square T 𝕜) :
    Matrix.trace ((F ⊗ₖ G) * top h) = F h h * Matrix.trace G := by
  simp [top,Matrix.trace,Matrix.mul_diagonal,Fintype.sum_prod_type,
    Finset.mul_sum]

theorem exchange (R : ℕ) (z : I → 𝕜) (F : I → I → Square H 𝕜)
    (P : Fin n → Gate I T 𝕜) (h : H) :
    Matrix.trace (rotated z F P ^ R * top h) =
      Matrix.trace (Matrix.diagonal (ordinaryWeights R z) * passage R F h *
        direct (fun i => plain R (P i))) := by
  rw [←back_const]
  unfold rotated
  rw [back_sum (fun (_ : Fin R) (a : Choices n I) =>
    closeSite z F (direct (fun i => unitAt (a i))) ⊗ₖ tensor (fun i => P i (a i).1 (a i).2)),
    Finset.sum_mul,Matrix.trace_sum, expand_direct (fun i => plain R (P i)),Finset.mul_sum,Matrix.trace_sum,
    ← Equiv.sum_comp collectSites]
  refine sum_congr rfl fun b _ => ?_
  rw [kron (fun j => closeSite z F (direct (fun i => unitAt (b j i))))
    (fun j => tensor (fun i => P i (b j i).1 (b j i).2)),pick,picked,
    tensor_back (fun j i => P i (b j i).1 (b j i).2),tensor_trace,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_comm]
  rfl

#print axioms kron
#print axioms pick
#print axioms exchange
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
end
