import StringsIX.SpinImpExchange
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Turn the extra site with an open auxiliary index into a
physical matrix between prescribed spin configurations. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
open Finset Matrix
open scoped Kronecker
set_option maxHeartbeats 820000
variable {n R : ℕ} {I H T 𝕜 : Type} [CommSemiring 𝕜]
variable [Fintype I] [Fintype H] [Fintype T] [DecidableEq I] [DecidableEq H] [DecidableEq T]

def closeSite (z : I → 𝕜) (F : I → I → Square H 𝕜) (U : Square I 𝕜) :=
  ∑ x : I × I, (z x.1 * U x.2 x.1) • F x.1 x.2

def passage (R : ℕ) (F : I → I → Square H 𝕜) (h : H) : Square (Fin R → I) 𝕜 :=
  Matrix.of fun x y => back (fun j => F (x j) (y j)) h h

theorem pass_factor (z : I → 𝕜) (F : I → I → Square H 𝕜)
    (U : Fin R → Square I 𝕜) (h : H) :
    back (fun j => closeSite z F (U j)) h h =
      Matrix.trace (Matrix.diagonal (ordinaryWeights R z) * passage R F h * tensor U) := by
  simp only [closeSite]
  rw [back_sum (fun j (x : I × I) => (z x.1 * U j x.2 x.1) • F x.1 x.2),
    Matrix.sum_apply,← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin R) (fun _ => I) (fun _ => I)).symm,
    Fintype.sum_prod_type]
  simp only [Matrix.trace,Matrix.diag_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.diagonal_mul,passage,Matrix.of_apply,tensor,Matrix.of_apply,ordinaryWeights]
  change back (fun j => (z (x j) * U j (y j) (x j)) • F (x j) (y j)) h h = _
  rw [back_smul,prod_mul_distrib,Matrix.smul_apply,smul_eq_mul]
  ac_rfl

theorem picked (z : I → 𝕜) (F : I → I → Square H 𝕜)
    (b : Fin R → Choices n I) (h : H) :
    back (fun j => closeSite z F (direct fun i => unitAt (b j i))) h h =
      Matrix.trace (Matrix.diagonal (ordinaryWeights R z) * passage R F h *
        direct fun i => unitAt (collectSites b i)) := by
  rw [pass_factor,←tensor_direct (fun j i => (unitAt (b j i) : Square I 𝕜))]
  simp only [collectSites,Equiv.coe_fn_mk,tensor_unit]

#print axioms pass_factor
#print axioms picked
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
end
