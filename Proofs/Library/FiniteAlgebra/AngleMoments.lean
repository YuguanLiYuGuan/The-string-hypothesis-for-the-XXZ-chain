import XXZ.PhaseThreeAngleInvert
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Intervals
/-! Binomial moments in (17). Apply the same finite difference once with
the odd indicator, once with the argument itself. -/
noncomputable section
open Finset
namespace XXZ.Step64.Angles

def half (n i : ℕ) : ℤ := (2*n+1).choose (n+1+i)

theorem diff (n i : ℕ) (hi : i≤n) :
    ((i+1:ℕ):ℤ)*N (n+1) (i+1) = (n+1:ℤ) * (half n i - half n (i+1)) := by
  have h := congrArg (fun x : ℕ => (x:ℤ)) (Nat.add_one_mul_choose_eq (2*n+1) (n+1+i))
  rw [Nat.cast_mul, Nat.cast_mul] at h
  unfold N half
  rw [← PhaseThreeCount.choose_plus (n+1) (i+1) (by omega),
    show 2*(n+1)=2*n+1+1 by omega,←Nat.add_assoc (n+1) i 1, Nat.choose_succ_succ]
  rw [Nat.choose_succ_succ] at h
  push_cast at h ⊢
  linear_combination -h

theorem parts (n : ℕ) (w : ℕ → ℤ) (h0 : w 0=0) :
    ∑ l ∈ Icc 1 (n+1), w l * ((l:ℤ)*N (n+1) l) =
    (n+1:ℤ) * ∑ i ∈ range (n+1), (w (i+1)-w i)*half n i := by
  have ht : ∑ i ∈ range (n+1), w (i+1) * half n (i+1) =
      ∑ i ∈ range (n+1), w i * half n i := by
    have he := (sum_range_succ' (fun i => w i*half n i) (n+1)).symm.trans
      (sum_range_succ (fun i => w i*half n i) (n+1))
    have hz : half n (n+1) = 0 := by
      unfold half
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    simpa only [h0,hz,zero_mul,mul_zero,add_zero] using he
  rw [show Icc 1 (n+1) = Ico 1 (n+1+1) by ext i; simp,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel,Nat.add_comm 1]
  trans (n+1:ℤ) * ∑ i ∈ range (n+1), w (i+1)*(half n i-half n (i+1))
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [diff n i (Nat.le_of_lt_succ (mem_range.mp hi)),mul_left_comm]
  simp_rw [mul_sub,sub_mul,sum_sub_distrib,ht]

theorem alt (n : ℕ) : ∑ i ∈ range (n+1), (-1:ℤ)^i * half n i = N n 0 := by
  rw [←sum_range_reflect]
  trans (-1:ℤ)^n * ∑ i ∈ range (n+1), (-1:ℤ)^i * (2*n+1).choose i
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hn := mem_range.mp hi
    rw [half, Nat.choose_symm_of_eq_add (show 2*n+1 = n+1+(n+1-1-i)+i by omega),
      ←mul_assoc,←pow_add,show n+i=(n+1-1-i)+2*i by omega, pow_add,pow_mul]
    norm_num
  rw [Int.alternating_sum_range_choose_eq_choose,←mul_assoc,←pow_add,←two_mul,pow_mul]
  simp [N]

theorem half_sum (n : ℕ) : ∑ i ∈ range (n+1), half n i = (4:ℤ)^n := by
  rw [←sum_range_reflect]
  trans ((∑ i ∈ range (n+1), (2*n+1).choose i:ℕ):ℤ)
  · rw [Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    have hn := mem_range.mp hi
    rw [half,Nat.choose_symm_of_eq_add (show 2*n+1=n+1+(n+1-1-i)+i by omega)]
  rw [Nat.sum_range_choose_halfway]; push_cast; rfl

end XXZ.Step64.Angles

