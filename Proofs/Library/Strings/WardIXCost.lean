import StringsIX.WardIXField

noncomputable section
namespace XXZ.StringsIX.EndSpin
open Complex Matrix Finset
open Filter hiding join
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Product
open XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Centered Centered.Cluster
open scoped Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n k : ℕ} {b z Δ : ℝ}


theorem ad_smul (D H : Physical n) (r : ℝ) :
    ad D (r • H) = r • ad D H := by simp only [ad,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem ad_swap (D S H : Physical n) (hc : Commute D S) :
    ad D (ad S H) = ad S (ad D H) := by
  simp only [ad,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,hc.eq]
  rw [Matrix.mul_assoc H S D,Matrix.mul_assoc H D S,hc.eq]
  abel

theorem ad_sz (i : ℕ) (H : Physical n) : ‖ad (Sz n i) H‖ ≤ 2*‖H‖ := by
  apply (norm_sub_le ..).trans
  have h := Sz_norm n i
  exact (add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans (by nlinarith [norm_nonneg H])

theorem single (k i : ℕ) (hi : i+1 < n) (b Δ : ℝ) :
    let H := Gibbs.Bond.pair b Δ 0 n i (i+1)
    ‖ad (fieldD n k) (ad (fieldD n k) H)‖ ≤ 4 * pairBound b Δ := by
  dsimp only
  rw [local_bond k i hi b Δ,ad_smul,ad_swap _ _ _ (comm_site n k i),
    local_bond k i hi b Δ,ad_smul,norm_smul,norm_smul,Real.norm_eq_abs]
  have hn (x : ℝ) (hx : 0 ≤ x) : |level n k i - level n k (i+1)| * x ≤ x :=
    mul_le_of_le_one_left hx (change n k i)
  refine (hn _ (by positivity)).trans ((hn _ (by positivity)).trans ?_)
  refine (ad_sz i _).trans ?_
  have he := ad_sz i (Gibbs.Bond.pair b Δ 0 n i (i+1))
  linarith [pair_norm b Δ 0 n i (i+1)]

theorem charge_cost (k n : ℕ) (b z Δ : ℝ) :
    ‖ad (fieldD n k) (ad (fieldD n k) (freeExponent b z Δ n))‖ ≤
      n * (4 * pairBound b Δ) := by
  have hc : Commute (fieldD n k) (∑ i ∈ range n, Gibbs.Bond.field z n i) :=
    Commute.sum_right _ _ _ fun i _ => (comm_site n k i).smul_right _
  rw [free_sum]
  have h (X Y : Physical n) : ad (fieldD n k) (X+Y) =
      ad (fieldD n k) X + ad (fieldD n k) Y := by
    rw [ad,ad,ad,mul_add,add_mul,add_sub_add_comm]
  have hs (X : ℕ → Physical n) : ad (fieldD n k) (∑ i ∈ range (n-1), X i) =
      ∑ i ∈ range (n-1), ad (fieldD n k) (X i) := by
    simp only [ad,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [h,show ad _ _ = 0 from sub_eq_zero.mpr hc.eq,zero_add,hs,hs]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (fun i hi => single k i (show i+1 < n by have := mem_range.mp hi; omega) b Δ)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..))
    (mul_nonneg (by norm_num) (pairBound_nonneg ..))

#print axioms ad_swap
#print axioms single
#print axioms charge_cost
end XXZ.StringsIX.EndSpin
end
