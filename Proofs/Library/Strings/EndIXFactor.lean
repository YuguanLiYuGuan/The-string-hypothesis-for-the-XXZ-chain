import StringsIX.ImpxIXSource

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

theorem sum_field (m : ℕ) (z : ℝ) :
    ∑ i, columnWeight z m i = (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ) := by
  rw [XXZ.AnnalsGibbs.Distinct.trace,←Fin.sum_univ_eq_sum_range,Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold columnWeight twist
  rw [← Complex.exp_nat_mul,← Complex.exp_add,Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem ratio_free (W : Q.Weights) (b z Δ : ℝ) (v : Fin d → ℂ) (R : ℕ) :
    weighted b z Δ (ordinary W d) v R b = (∑ i, v i) * relativeTrace W b z Δ R := by
  rw [weighted_ratio,relativeTrace,←mul_div_assoc]
  congr 1
  let A := evolution (ordinaryJ (R:=R) W) b
  let u := ordinaryWeights R (spinWeight z)
  change Matrix.trace (Matrix.diagonal (allWeights R v (spinWeight z)) *
    evolution (extend (Fin d) (ordinaryJ W)) b) = _ * Matrix.trace (Matrix.diagonal u * A)
  rw [extend_time]
  simp only [u,A,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,Fintype.sum_prod_type,
    allWeights,ordinaryWeights,extend,Matrix.blockDiagonal_apply,ite_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Finset.sum_mul,mul_assoc]

#print axioms sum_field
#print axioms ratio_free
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
