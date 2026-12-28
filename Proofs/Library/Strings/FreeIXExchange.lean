import StringsIX.ProjIXExchange

/-! Arbitrary joint insertion on the thermal pairs of the column.
This realizes a choice of free-boundary generator on rotating back. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix
open scoped Kronecker
set_option maxHeartbeats 820000
variable {n R : ℕ} {I H T 𝕜 : Type} [CommSemiring 𝕜]
variable [Fintype I] [Fintype H] [Fintype T] [DecidableEq I] [DecidableEq H] [DecidableEq T]


def cut (h : H) (U : Square T 𝕜) : Square (H × (Fin n → T)) 𝕜 :=
  Matrix.single h h (1:𝕜) ⊗ₖ tensor (fun _ => U)

def openRow (U : Square T 𝕜) (R : ℕ) (K : Gate I T 𝕜) : Square (Fin R → I) 𝕜 :=
  Matrix.of fun x u => Matrix.trace (back (fun j => K (x j) (u j)) * U)

theorem cut_pick (h : H) (U : Square T 𝕜) (F : Square H 𝕜)
    (G : Square (Fin n → T) 𝕜) :
    Matrix.trace ((F ⊗ₖ G) * cut h U) =
      F h h * Matrix.trace (G * tensor (fun _ => U)) := by
  rw [cut,←mul_kronecker_mul,Matrix.trace_kronecker]
  simp [Matrix.trace_mul_single]

theorem cut_exchange (U : Square T 𝕜) (R : ℕ) (z : I → 𝕜) (F : I → I → Square H 𝕜)
    (P : Fin n → Gate I T 𝕜) (h : H) :
    Matrix.trace (rotated z F P ^ R * cut (n:=n) h U) =
      Matrix.trace (Matrix.diagonal (ordinaryWeights R z) * passage R F h *
        direct (fun i => openRow U R (P i))) := by
  rw [←back_const]
  unfold rotated
  rw [back_sum (fun (_ : Fin R) (a : Choices n I) =>
    closeSite z F (direct (fun i => unitAt (a i))) ⊗ₖ tensor (fun i => P i (a i).1 (a i).2)),
    Finset.sum_mul,Matrix.trace_sum, expand_direct (fun i => openRow U R (P i)),Finset.mul_sum,Matrix.trace_sum,
    ← Equiv.sum_comp collectSites]
  refine sum_congr rfl fun b _ => ?_
  rw [kron (fun j => closeSite z F (direct (fun i => unitAt (b j i))))
    (fun j => tensor (fun i => P i (b j i).1 (b j i).2)),cut_pick,picked,
    tensor_back (fun j i => P i (b j i).1 (b j i).2),tensor_mul,tensor_trace,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_comm]
  rfl

#print axioms cut_pick
#print axioms cut_exchange
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
end
