import XXZ.Paper93BJWPaths

open Finset
namespace XXZ.Paper93B.Walk
variable {s t i j n : ℕ}

def Z (s t : ℕ) (r : ℤ) (i : ℕ) := ∑ j ∈ range (t+1), W j r * V s t i j

theorem padded (hs : 2 ≤ s) (t i : ℕ) (r : ℤ) :
    (∑ j ∈ range (t+1+1), W j r * V s t i j) = Z s t r i := by
  have hh := Nat.le_mul_of_pos_right (t+1) (by omega : 0 < s)
  rw [sum_range_succ,V_support hs (t:=t) (j:=t+1) (i:=i) (by omega),mul_zero,add_zero]
  rfl

theorem Z_out (hs : 2 ≤ s) (t : ℕ) (r : ℤ) : Z s t r s = 0 := by
  simp [Z,V_out hs]

theorem Z_slide (hs : 2 ≤ s) (t : ℕ) (r : ℤ) (hi : i+1 < s) :
    Z s (t+1) r (i+1) = Z s t r i + Z s t r (i+2) := by
  conv_lhs => unfold Z
  simp only [V,ite_eq_left hi, mul_add,sum_add_distrib,padded hs]

theorem Z_hit (hs : 2 ≤ s) (t : ℕ) (r : ℤ) :
    Z s (t+1) r 0 = 2*Z s t r 1 + (Z s t (r-1) (s-1) + Z s t (r+1) (s-1)) := by
  conv_lhs => unfold Z
  simp only [V,mul_add,sum_add_distrib]
  congr 1
  · simp only [mul_left_comm (W _ _) 2, ← Finset.mul_sum,padded hs]
  · rw [sum_range_succ']
    simp [W,add_mul,Finset.sum_add_distrib,Z]

theorem split_walk (hs : 2 ≤ s) (t : ℕ) (r : ℤ) (i : ℕ) (hi : i < s) :
    W t (r*s+i) = Z s t r i + Z s t (r+1) (s-i) := by
  induction t generalizing r i with
  | zero =>
    have h0 : s-i ≠ 0 := by omega
    by_cases he : i = 0
    · subst i
      simp [Z,W,V, show s ≠ 0 by omega]
    have hz : r*(s:ℤ)+i ≠ 0 := by
      by_cases hr : 0 ≤ r
      · have := mul_nonneg hr (show 0 ≤ (s:ℤ) by omega)
        omega
      have := mul_le_mul_of_nonneg_right (show r ≤ -1 by omega) (show 0 ≤ (s:ℤ) by omega)
      rw [neg_one_mul] at this
      omega
    simp [Z,W,V,h0,he,hz]
  | succ t ih =>
    have e (a : ℕ) (ha : a ≤ s) :
        W t (r*s+a) = Z s t r a + Z s t (r+1) (s-a) := by
      rcases ha.eq_or_lt with rfl|hlt
      · simpa only [Nat.sub_self,Nat.sub_zero,Z_out hs,zero_add,Nat.cast_zero,add_zero,
          add_mul,one_mul] using ih (r+1) 0 (by omega)
      exact ih r a hlt
    cases i with
    | zero =>
      rw [Nat.cast_zero,add_zero,Nat.sub_zero,Z_out hs,add_zero,Z_hit hs,W,
        show r*(s:ℤ)-1 = (r-1)*s+↑(s-1) by rw [Nat.cast_sub (by omega : 1 ≤ s)];push_cast;ring,
        ih (r-1) (s-1) (by omega),show r*(s:ℤ)+1 = r*s+↑(1:ℕ) by simp,
        ih r 1 (by omega), show s-(s-1)=1 by omega,sub_add_cancel]
      ring
    | succ i =>
      have e' := Z_slide hs t (r+1) (i:=s-(i+1)-1) (by omega)
      rw [show s-(i+1)-1+1=s-(i+1) by omega,show s-(i+1)-1+2=s-i by omega,
        show s-(i+1)-1=s-(i+2) by omega] at e'
      rw [W, Z_slide hs t r hi,e',
        show r*(s:ℤ)+↑(i+1)-1 = r*s+i by push_cast;ring,
        show r*(s:ℤ)+↑(i+1)+1 = r*s+↑(i+2) by push_cast;ring,
        e i (by omega),e (i+2) (by omega)]
      ring

theorem at_zero (hs : 2 ≤ s) (t : ℕ) (r : ℤ) :
    W t (r*s) = ∑ j ∈ range (t+1), W j r * V s t 0 j := by
  change W t (r*s) = Z s t r 0
  simpa only [Nat.cast_zero,add_zero,Nat.sub_zero,Z_out hs] using split_walk hs t r 0 (by omega)

end XXZ.Paper93B.Walk
