import StringsIX.EnergyIXTrace
import StringsIX.EnergyIXLocal
import StringsIX.TipIXWords
import AnnalsGibbs.MedianFieldNorm
import StringsIX.TrIXDiv

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}

def numerator (b z Δ ε : ℝ) (P : ChainOp) (n : ℕ) (t : ℂ) :=
  mean (freeExponent b z Δ n) (NormedSpace.exp ((ε*t) • Energy.bonds Δ n) * P n)

def part (b z Δ ε : ℝ) := numerator b z Δ ε 1

theorem diff_num (b z Δ ε : ℝ) (P : ChainOp) (n : ℕ) :
    Differentiable ℂ (numerator b z Δ ε P n) := by
  let f := (Matrix.traceLinearMap (Bits n) ℂ ℂ).toContinuousLinearMap
  intro t
  have h : DifferentiableAt ℂ (fun x : ℂ => NormedSpace.exp ((ε*x) • Energy.bonds Δ n)) t :=
    (hasDerivAt_exp_smul_const (Energy.bonds Δ n) ((ε:ℂ)*t)).differentiableAt.comp t
      (differentiableAt_const _ |>.mul differentiableAt_id)
  exact (f.differentiableAt.comp t (differentiableAt_const _ |>.mul
    (h.mul_const (P n))))

theorem bonds_norm (Δ : ℝ) (n : ℕ) : ‖Energy.bonds Δ n‖ ≤ pairBound 1 Δ * n := by
  rw [bonds_eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i (_ : i ∈ range (n-1)) =>
    pair_norm 1 Δ 0 n i (i+1))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) (pairBound_nonneg ..)

theorem norm_num (b z : ℝ) (he : |ε| * pairBound 1 Δ ≤ d) (hP : ‖P n‖ ≤ 1)
    (ht : ‖t‖ ≤ 1) : ‖numerator b z Δ ε P n t‖ ≤ Real.exp (d*n) := by
  refine (norm_state_trace (free_self b z Δ n) _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hP).trans ((exp_operator_bound _).trans ?_)))
  rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.exp_le_exp]
  refine (mul_le_mul (mul_le_of_le_one_right (abs_nonneg ε) ht) (bonds_norm Δ n)
    (norm_nonneg _) (abs_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)

theorem part_zero (b z Δ ε : ℝ) (t : ℂ) : part b z Δ ε 0 t = 1 := by
  have hh : Energy.bonds Δ 0 = 0 := norm_le_zero_iff.mp (by simpa using bonds_norm Δ 0)
  simp only [part,numerator,hh,smul_zero,NormedSpace.exp_zero,Pi.one_apply,
    mul_one,mean,mean_one (free_self b z Δ _)]

theorem part_center (b z Δ ε : ℝ) (n : ℕ) : part b z Δ ε n 0 = 1 := by
  simp only [part,numerator,mul_zero,zero_smul,NormedSpace.exp_zero,Pi.one_apply,
    mul_one,mean,mean_one (free_self b z Δ _)]

#print axioms diff_num
#print axioms bonds_norm
#print axioms norm_num
#print axioms part_zero
#print axioms part_center
end XXZ.StringsIX.TraceLimit
end
