import StringsIX.CumulIXPeriod

/-! Write the normalized finite trace as the exponential moment in a
product state. This exposes the input to the short-time cluster estimate.
The field z is arbitrary and real. It enters the state and not the
interaction graph of the generator. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Gibbs Matrix Bethe
variable {W : Q.Weights} {Δ : ℝ}

def probability (z : ℝ) (s : Bool) :=
  Real.exp (z * ((if s then (1:ℝ) else 0) - 1/2)) / spinSum z

theorem probability_pos (z : ℝ) (s : Bool) : 0 < probability z s :=
  div_pos (Real.exp_pos _) (spinSum_pos z)

theorem probability_sum (z : ℝ) : ∑ s, probability z s = 1 := by
  rw [Fintype.sum_bool,probability,probability,← add_div,div_eq_one_iff_eq (spinSum_pos z).ne']
  simp only [spinSum,ite_true,Bool.false_eq_true,ite_false,mul_add,mul_one,← Real.exp_add]
  rw [add_comm]
  congr 2 <;> ring

theorem probability_entry (z : ℝ) (s : Bool) :
    (probability z s : ℂ) = spinWeight z s / spinSum z := by
  rw [probability,spin_field,Complex.ofReal_div,Complex.ofReal_exp]
  push_cast
  cases s <;> simp

def law (R : ℕ) (z : ℝ) (x : Spins R) := ∏ i, probability z (x i)

theorem law_sum (R : ℕ) (z : ℝ) : ∑ x, law R z x = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun (_ : Fin R) (s : Bool) => probability z s)]
  simp only [probability_sum,prod_const_one]

theorem law_entry (R : ℕ) (z : ℝ) (x : Spins R) :
    (law R z x : ℂ) = gibbs (field R z) x / ((spinSum z:ℂ)^R) := by
  rw [law,Complex.ofReal_prod,←basic_weights,ordinaryWeights]
  simp only [probability_entry,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]

def moment (W : Q.Weights) (z : ℝ) (R : ℕ) (b : ℝ) :=
  Matrix.trace (diagonal (fun x => (law R z x : ℂ)) * evolution (ordinaryJ W) b)

def echo (W : Q.Weights) (z : ℝ) (R : ℕ) (b : ℝ) := log (moment W z R b)

theorem moment_zero (W : Q.Weights) (z : ℝ) (R : ℕ) : moment W z R 0 = 1 := by
  rw [moment,Complex.ofReal_zero,at_time_zero,mul_one,trace_diagonal,←Complex.ofReal_sum,
    law_sum,Complex.ofReal_one]

theorem moment_ratio (W : Q.Weights) (z : ℝ) (R : ℕ) (b : ℝ) :
    moment W z R b = partitionC (ordinaryJ W) (gibbs (field R z)) b / ((spinSum z:ℂ)^R) := by
  simp only [moment,partitionC,Matrix.trace,diag_apply,diagonal_mul,law_entry,Finset.sum_div]
  exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _

theorem echo_log (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z b : ℝ) (hR : 2 ≤ R) :
    echo W z R b = log (partitionC (ordinaryJ W) (gibbs (field R z)) b) -
      (Real.log (spinSum z ^ R) : ℂ) := by
  have hp : 0 < Gibbs.partition (K z Δ R b) := partition_pos (Bond.exponent_self _ _ _ _ _ _ _ _)
  have hq := spinSum_pos z
  rw [echo,moment_ratio,periodic_partition hW hw hΔ z b hR,←Complex.ofReal_pow,
    ←Complex.ofReal_div,← Complex.ofReal_log (by positivity),
    ←Complex.ofReal_log (by positivity),Real.log_div (by positivity) (by positivity),
    Complex.ofReal_sub]

theorem affine (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∃ c : ℂ, finite z Δ L = fun y => c + echo W z L y / L := by
  filter_upwards [eventually_ge_atTop 2] with L hL
  refine ⟨(Real.log (spinSum z ^ L) : ℂ)/L,?_⟩
  rw [←normalized_log hW hw hΔ z hL]
  funext y
  rw [echo_log hW hw hΔ z y hL,sub_div]
  abel

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.probability_pos
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.probability_sum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.probability_entry
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.law_sum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.law_entry
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.moment_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.moment_ratio
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.echo_log
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.affine
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
