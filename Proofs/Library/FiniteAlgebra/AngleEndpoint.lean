import XXZ.PhaseThreeAngleFactor

/-! Step 65 (19). Count the directions and sum the orders listed
in (19). The binomial multiplicities are defined independently of
the matrix; this verification of their distribution does not prove
the Smith factors of the matrix. -/
noncomputable section
open Finset
namespace XXZ.Step65.Angle

def prev (n j : ℕ) := if j=0 then 0 else (2*n).choose (j-1)
def dimension (n j : ℕ) := (2*n).choose j - prev n j

theorem dim_add {n j : ℕ} (h : j ≤ n) :
    dimension n j + prev n j = (2*n).choose j := by
  apply Nat.sub_add_cancel
  cases j with
  | zero => simp [prev]
  | succ j =>
    simp only [prev, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    apply le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)

theorem prefix_dim {n j : ℕ} (h : j ≤ n) :
    ∑ k ∈ range (j+1), dimension n k = (2*n).choose j := by
  induction j with
  | zero => simp [dimension,prev]
  | succ j ih =>
    rw [sum_range_succ,ih (by omega),add_comm]
    simpa [prev] using dim_add h

theorem rank_defect {n : ℕ} (hn : 0<n) :
    ∑ k ∈ range n, dimension n k = (2*n).choose (n-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using prefix_dim (Nat.le_succ j)

theorem at_least {n j : ℕ} (hj : 0<j) (hl : j≤2*n) :
    ∑ m ∈ range n with j ≤ 2*n-2*m, dimension n m = (2*n).choose ((2*n-j)/2) := by
  have he : (range n).filter (fun m => j ≤ 2*n-2*m) = range ((2*n-j)/2+1) := by
    ext m
    simp only [mem_filter,mem_range]
    omega
  rw [he]
  exact prefix_dim (by omega)

theorem total_half (n : ℕ) :
    2 * ∑ k ∈ range n, (2*n).choose k + n.centralBinom = 4^n := by
  have hh := Nat.sum_range_choose (2*n)
  rw [show 2*n+1=n+(n+1) by omega, sum_range_add, sum_range_succ'
    (fun i => (2*n).choose (n+i)) n, pow_mul] at hh
  have he : ∑ i ∈ range n, (2*n).choose (n+(i+1)) =
      ∑ i ∈ range n, (2*n).choose i := by
    rw [← sum_range_reflect (fun i => (2*n).choose i) n]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [he,Nat.add_zero] at hh
  rw [two_mul,add_assoc]
  exact hh

theorem order_sum (n : ℕ) :
    ∑ m ∈ range n, dimension n m * (2*n-2*m) = endOrder n := by
  have he (m : ℕ) (hm : m ∈ range n) :
      dimension n m * (2*n-2*m) =
      ∑ i ∈ range n, if m ≤ i then 2 * dimension n m else 0 := by
    rw [←sum_filter]
    rw [show (range n).filter (fun i => m ≤ i) = Ico m n by ext i; simp [and_comm]]
    rw [sum_const, Nat.card_Ico,smul_eq_mul,←Nat.mul_sub_left_distrib]
    ring
  rw [sum_congr rfl he,sum_comm]
  trans 2 * ∑ i ∈ range n, (2*n).choose i
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [←sum_filter,show (range n).filter (fun m => m ≤ i) = range (i+1) by
      ext m; simp only [mem_filter,mem_range]; omega]
    rw [←mul_sum,prefix_dim hi'.le]
  rw [endOrder,←total_half,Nat.add_sub_cancel]

end XXZ.Step65.Angle

