import StringsIX.ZeroIXSwap
import AnnalsGibbs.MedianFieldNorm
import StringsIX.ClusterIXUnits

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
variable {R : ℕ} {A₁ A₂ : Product.Physical R} {S : Finset (Fin R)}

def evaluate (R : ℕ) (z : ℝ) (Y : Product.Physical R) := expected z (NormedSpace.exp Y)

theorem eval_bound (z : ℝ) (Y : Product.Physical R) :
    ‖evaluate R z Y‖ ≤ Real.exp ‖Y‖ := by
  unfold evaluate expected
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, law R z x * Real.exp ‖Y‖ := by
      refine sum_le_sum fun x _ => ?_
      have hp : 0 ≤ law R z x := prod_nonneg (fun _ _ => (probability_pos _ _).le)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left
        ((Gibbs.Centered.Cluster.coefficient _ x x).trans (exp_operator_bound Y)) hp
    _ = _ := by rw [← sum_mul,law_sum,one_mul]

theorem eval_diff (z : ℝ) (Y Z : Product.Physical R) :
    Differentiable ℂ (fun x : ℂ => evaluate R z (Y + x • Z)) := by
  intro x
  apply AnalyticAt.differentiableAt
  have h : AnalyticAt ℂ (fun t : ℂ => Y + t • Z) x :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h' := (NormedSpace.exp_analytic _).comp h
  unfold evaluate expected
  refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
  exact ((Matrix.entryLinearMap ℂ ℂ i i).toContinuousLinearMap.analyticAt _).comp h'

theorem eval_zero (z : ℝ) : evaluate R z 0 = 1 := by
  simp only [evaluate,expected,NormedSpace.exp_zero,Matrix.one_apply_eq,mul_one]
  rw [← Complex.ofReal_sum,law_sum,Complex.ofReal_one]

#print axioms eval_diff
end XXZ.StringsIX.FiniteDifference
end
