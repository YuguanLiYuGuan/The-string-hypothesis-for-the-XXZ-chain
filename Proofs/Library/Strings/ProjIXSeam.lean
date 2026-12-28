import StringsIX.SpinImpExp

/-! Compare a product of rows with its exponential for an arbitrary
matrix inserted at the seam. There is no commutativity assumption
on the insertion. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
open Complex Finset Filter
open scoped Topology
set_option maxHeartbeats 720000
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def recorded (M : Square I ℂ) (P : ℂ → Square I ℂ) (b : Variables n) :=
  Matrix.trace (M * direct (fun i => P (b i)))

def bulk (M J : Square I ℂ) (t : ℂ) := Matrix.trace (M * evolution J t)

theorem bulk_regular (M J : Square I ℂ) : AnalyticAt ℂ (bulk M J) 0 := by
  unfold bulk
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro x _
  apply Finset.analyticAt_fun_sum
  intro y _
  exact analyticAt_const.mul (time_analytic J y x)

theorem expand (M : Square I ℂ) (A : Fin n → Square I ℂ) :
    Matrix.trace (M * direct A) =
    ∑ x : Fin n → I × I,
      Matrix.trace (M * direct (fun i => unitAt (x i))) * ∏ i, A i (x i).1 (x i).2 := by
  rw [expand_direct,Finset.mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_comm]

theorem same {P : ℂ → Square I ℂ} {J : Square I ℂ} (h : FirstOrder P J)
    (M : Square I ℂ) (n : ℕ) :
    Same (recorded (n:=n) M P) (fun b => bulk M J (∑ i, b i)) := by
  unfold recorded bulk
  conv => lhs; intro b; rw [expand]
  conv => rhs; intro b; rw [←time_product,expand]
  let C (x : Fin n → I × I) := Matrix.trace (M * direct (fun i => unitAt (x i)))
  refine Same.sum univ (a:=fun x b => C x * ∏ i, P (b i) (x i).1 (x i).2)
    (b:=fun x b => C x * ∏ i, evolution J (b i) (x i).1 (x i).2) (fun x => ?_)
  refine (Same.scalar _).times ?_
  refine Same.product univ (a:=fun i b => P (b i) (x i).1 (x i).2)
    (b:=fun i b => evolution J (b i) (x i).1 (x i).2) (fun i => ?_)
  refine Same.single (h.analytic _ _) (time_analytic J _ _) ?_ ?_ i
  · rw [h.zero,at_time_zero]
  rw [(h.linear _ _).deriv,(time_step J _ _ 0).deriv,at_time_zero,one_mul]

#print axioms bulk_regular
#print axioms expand
#print axioms same
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Extra
end
