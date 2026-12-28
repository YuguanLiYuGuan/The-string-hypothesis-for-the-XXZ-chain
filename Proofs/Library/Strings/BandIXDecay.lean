import StringsIX.BandIXBell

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

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}

theorem series_bound (hc : 0 ≤ C) (hK : 0 ≤ K) (hx : 0 ≤ x) (n : ℕ) :
    x^n * weight C K n 1 / n.factorial ≤
      K * Real.exp (x*C) * Real.exp (K * Real.exp (x*C)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ K * Real.exp (x*C)) (n+1)) (by positivity))
  rw [weight,pow_one,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  push_cast
  have h := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ x*C*(1+(i:ℝ))) n
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ K * K^i / i.factorial by positivity)
  have hex : Real.exp (x*C*(1+(i:ℝ))) = Real.exp (x*C) * Real.exp (x*C)^i := by
    rw [mul_add,mul_one,Real.exp_add,mul_comm (x*C) i,Real.exp_nat_mul]
  rw [hex] at ht
  simp only [mul_pow] at ht ⊢
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_) <;> ring

theorem series_bound_geometric (hc : 0 ≤ C) (hK : 0 ≤ K) (hx : 0 ≤ x) (n : ℕ) :
    x^n * weight C K n 1 / n.factorial ≤
      (K * Real.exp ((2*x)*C) * Real.exp (K * Real.exp ((2*x)*C))) * (1/2)^n := by
  have ht := mul_le_mul_of_nonneg_right (series_bound hc hK
    (show 0 ≤ 2*x by positivity) n) (by positivity : 0 ≤ (1/(2:ℝ))^n)
  rw [mul_pow] at ht
  rw [_root_.one_div_pow] at ht
  rw [_root_.one_div_pow]
  refine le_trans (le_of_eq ?_) ht
  field_simp

#print axioms series_bound
#print axioms series_bound_geometric
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
