import XXZ.PhaseThreeAngleDivisors

/-! T_r(-1) and T_r(-1/2) turn the two special evaluations of the
row-generating polynomial into the two divisibility tests. -/
noncomputable section
open Finset Polynomial
open Polynomial.Chebyshev (T T_add_two)
namespace XXZ.Step64.Angles
open PhaseThreeCount

theorem two (r : ℕ) : (T ℤ (r:ℤ)).eval (-1) = -weight 2 r := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [weight,pick]
  | one => norm_num [weight,pick]
  | more r ih ij =>
    rw [Nat.cast_add,Nat.cast_ofNat,T_add_two,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,
      ←Nat.cast_succ,ih,ij]
    simp only [weight,pick]
    split_ifs <;> norm_num <;> omega

theorem three (r : ℕ) :
    2 * (T ℚ (r:ℤ)).eval (-(1/2:ℚ)) = -(weight 3 r : ℚ) := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [weight,pick]
  | one => norm_num [weight,pick]
  | more r ih ij =>
    rw [Nat.cast_add,Nat.cast_ofNat,T_add_two,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,
      ←Nat.cast_succ]
    have he : weight 3 (r+2) + weight 3 (r+1) + weight 3 r = 0 := by
      simp only [weight,pick]
      split_ifs <;> omega
    have he' : (weight 3 (r+2):ℚ) + weight 3 (r+1) + weight 3 r = 0 := by exact_mod_cast he
    linear_combination he' -ij -ih

def N (n l : ℕ) : ℤ := (2*n).choose (n-l)
def column (n b s : ℕ) := ∑ r ∈ range (n/s), weight b (r+1)*N n ((r+1)*s)

variable {n s : ℕ} {t : ℕ → ℕ}

theorem r_count (h : Rows n s t) :
    2 * column n 2 s = N n 0 - t 0 := by
  have hh := h.inversion (-1:ℤ)
  rw [show (2+2*(-1):ℤ)=0 by decide, sum_range_succ'] at hh
  simp only [pow_zero,mul_one, pow_succ, mul_zero,sum_const_zero,two] at hh
  simp only [column,N, Nat.sub_zero, mul_comm (weight _ _) _]
  simp only [mul_neg,sum_neg_distrib] at hh
  linear_combination hh

theorem distinct_count (h : Rows n s t) :
    column n 3 s = N n 0 - ∑ k ∈ range (n/s+1), (t k:ℤ) := by
  have hh := h.inversion (-(1/2:ℚ))
  rw [show (2+2*(-(1/2:ℚ)))=1 by norm_num,mul_sum] at hh
  simp only [one_pow,mul_one,mul_left_comm (2:ℚ) (Nat.cast _ : ℚ),three,
    mul_neg,sum_neg_distrib] at hh
  have he : ∑ r ∈ range (n/s), ((2*n).choose (n-(r+1)*s):ℚ) * (weight 3 (r+1):ℚ) =
       ((2*n).choose n:ℚ) - ∑ k ∈ range (n/s+1), (t k:ℚ) := by
    linear_combination hh
  simp only [column,N,Nat.sub_zero,mul_comm (weight _ _) _]
  exact_mod_cast he

theorem singleton (n : ℕ) : Rows n 1 (fun k => if k=n then 1 else 0) := by
  intro r hr
  simp only [Nat.div_one] at hr ⊢
  simp [mul_ite,hr]

theorem one_two {n : ℕ} (hn : 0<n) : 2 * column n 2 1 = N n 0 := by
  simpa [hn.ne] using r_count (singleton n)

theorem one_three (n : ℕ) : column n 3 1 = N n 0 - 1 := by
  simpa using distinct_count (singleton n)

end XXZ.Step64.Angles

