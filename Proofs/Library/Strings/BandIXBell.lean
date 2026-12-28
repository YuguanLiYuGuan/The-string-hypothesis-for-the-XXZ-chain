import StringsIX.SeamIXHot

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

/-- Truncating the moment at the order under consideration makes the initial
value one and only increases the available bound at the next step. -/
def weight (C K : ℝ) (n k : ℕ) : ℝ :=
  C^n * K^k * ∑ i ∈ range (n+1), (k+(i:ℝ))^n * K^i / i.factorial

theorem weight_zero : weight C K 0 k = K^k := by simp [weight]

theorem weight_nonneg (hc : 0 ≤ C) (hK : 0 ≤ K) (n k : ℕ) : 0 ≤ weight C K n k := by
  unfold weight
  positivity

theorem moment_next (hK : 0 ≤ K) (n k : ℕ) :
    (k:ℝ) * (∑ i ∈ range (n+1), (k+(i:ℝ))^n * K^i / i.factorial)
    + K * (∑ i ∈ range (n+1), ((k+1:ℕ)+(i:ℝ))^n * K^i / i.factorial)
    ≤ ∑ i ∈ range (n+1+1), (k+(i:ℝ))^(n+1) * K^i / i.factorial := by
  let f (i : ℕ) := (k+(i:ℝ))^n * K^i / i.factorial
  have e : ∑ i ∈ range (n+1+1), (i:ℝ) * f i =
      K * (∑ i ∈ range (n+1), ((k+1:ℕ)+(i:ℝ))^n * K^i / i.factorial) := by
    rw [sum_range_succ',Nat.cast_zero,zero_mul,add_zero,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [f,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [show (k:ℝ)+(i+1) = (k+1)+i by ring]
    field_simp
  have h : (∑ i ∈ range (n+1), f i) ≤ ∑ i ∈ range (n+1+1), f i := by
    rw [sum_range_succ f (n+1)]
    have ht : 0 ≤ f (n+1) := by unfold f; positivity
    exact le_add_of_nonneg_right ht
  rw [←e]
  refine (add_le_add (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)) (le_refl _)).trans_eq ?_
  rw [Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [f,pow_succ]
  ring

theorem weight_next (hc : 0 ≤ C) (hK : 0 ≤ K) (n k : ℕ) :
    C * k * weight C K n k + C * weight C K n (k+1) ≤ weight C K (n+1) k := by
  have h := mul_le_mul_of_nonneg_left (moment_next hK n k)
    (show 0 ≤ C^(n+1)*K^k by positivity)
  unfold weight
  refine le_trans (le_of_eq ?_) h
  rw [pow_succ K k,pow_succ C n]
  ring

#print axioms weight_zero
#print axioms weight_nonneg
#print axioms moment_next
#print axioms weight_next
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
