import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Expansion in matrix units in a prescribed order. We need both
the forward order on the rows and the reverse order on the sites.
No commutation of operators on overlapping spins is used. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Finset
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
variable {M I : Type} [Semiring M] [Fintype I]

def direct (f : Fin n → M) := ((List.finRange n).map f).prod
def back (f : Fin n → M) := ((List.finRange n).reverse.map f).prod

theorem direct_succ (f : Fin (n+1) → M) :
    direct f = f 0 * direct (fun i => f i.succ) := by
  simp [direct,List.finRange_succ,Function.comp_def]

theorem back_succ (f : Fin (n+1) → M) :
    back f = back (fun i => f i.succ) * f 0 := by
  simp [back,List.finRange_succ,Function.comp_def]

theorem split_sum {G : Type} [AddCommMonoid G] (f : (Fin (n+1) → I) → G) :
    ∑ x, f x = ∑ a : I, ∑ y : Fin n → I, f (Fin.cons a y) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => I)) f,Fintype.sum_prod_type]
  rfl

theorem direct_sum (f : Fin n → I → M) :
    direct (fun i => ∑ x, f i x) = ∑ x : Fin n → I, direct (fun i => f i (x i)) := by
  induction n with
  | zero => simp [direct]
  | succ n ih =>
    rw [direct_succ,ih (fun i => f i.succ),Finset.sum_mul,split_sum]
    simp only [direct_succ,Fin.cons_zero,Fin.cons_succ,Finset.mul_sum]

theorem back_sum (f : Fin n → I → M) :
    back (fun i => ∑ x, f i x) = ∑ x : Fin n → I, back (fun i => f i (x i)) := by
  induction n with
  | zero => simp [back]
  | succ n ih =>
    rw [back_succ,ih (fun i => f i.succ),Finset.mul_sum]
    conv_rhs => rw [split_sum]
    simp only [back_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_mul]

variable {𝕜 : Type} [CommSemiring 𝕜] [DecidableEq I]
abbrev Square (I : Type) (𝕜 : Type) := Matrix I I 𝕜

theorem direct_smul (z : Fin n → 𝕜) (f : Fin n → Square I 𝕜) :
    direct (fun i => z i • f i) = (∏ i, z i) • direct f := by
  induction n with
  | zero => simp [direct]
  | succ n ih =>
    rw [direct_succ,direct_succ f,ih (fun i => z i.succ) (fun i => f i.succ),
      Fin.prod_univ_succ,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem back_smul (z : Fin n → 𝕜) (f : Fin n → Square I 𝕜) :
    back (fun i => z i • f i) = (∏ i, z i) • back f := by
  induction n with
  | zero => simp [back]
  | succ n ih =>
    rw [back_succ,back_succ f,ih (fun i => z i.succ) (fun i => f i.succ),
      Fin.prod_univ_succ,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

/-- A matrix on a finite product of spin spaces. -/
def tensor (A : Fin n → Square I 𝕜) : Square (Fin n → I) 𝕜 :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

omit [DecidableEq I] in
theorem tensor_mul (A D : Fin n → Square I 𝕜) :
    tensor A * tensor D = tensor (fun i => A i * D i) := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.mul_apply,←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (u : I) => A i (x i) u * D i u (y i))).symm

omit [Fintype I] in
theorem tensor_one : tensor (fun _ : Fin n => (1:Square I 𝕜)) = 1 := by
  ext x y
  by_cases h : x=y
  · subst y;simp [tensor]
  rw [Matrix.one_apply_ne h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

theorem tensor_back (f : Fin R → Fin n → Square I 𝕜) :
    back (fun j => tensor (f j)) = tensor (fun i => back (fun j => f j i)) := by
  induction R with
  | zero => simp [back,tensor_one]
  | succ R ih =>
    simp only [back_succ,ih (fun j => f j.succ),tensor_mul]

omit [DecidableEq I] in
theorem tensor_trace (f : Fin n → Square I 𝕜) :
    Matrix.trace (tensor f) = ∏ i, Matrix.trace (f i) := by
  simp only [Matrix.trace,tensor,Matrix.diag_apply,Matrix.of_apply]
  exact (Fintype.prod_sum (fun (i : Fin n) (u : I) => f i u u)).symm

def unitAt (x : I × I) : Square I 𝕜 := Matrix.single x.1 x.2 1

theorem expand_unit (A : Square I 𝕜) :
    A = ∑ x : I × I, A x.1 x.2 • (unitAt x : Square I 𝕜) := by
  ext i j
  simp [Fintype.sum_prod_type,Matrix.sum_apply,unitAt,Matrix.single_apply,ite_and]

theorem expand_direct (A : Fin n → Square I 𝕜) :
    direct A =
      ∑ x : Fin n → I × I, (∏ i, A i (x i).1 (x i).2) •
        direct (fun i => (unitAt (x i) : Square I 𝕜)) := by
  have h := direct_sum (fun (i : Fin n) (x : I × I) =>
    A i x.1 x.2 • (unitAt x : Square I 𝕜))
  simp only [←expand_unit,direct_smul] at h
  exact h

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.direct_sum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.back_sum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.tensor_mul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.tensor_one
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.tensor_back
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.tensor_trace
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.expand_direct
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
