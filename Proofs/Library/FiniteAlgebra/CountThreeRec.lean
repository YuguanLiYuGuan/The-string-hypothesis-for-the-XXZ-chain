import XXZ.PhaseThreeCount
import Mathlib.Tactic.LinearCombination

/-! Step 61 §7, the cubic denominator for s = 3.
Pascal's rule yields the recurrence associated with
(1−3v)^2 − u v^3 both for the binomial coefficients appearing in
the rows and for the coefficients of (1−3v) divided by that denominator. -/

namespace XXZ.PhaseThreeCount.Three

/-- Coefficient of x^i in (2+x+x⁻¹)^n. Use the positive offset so
that the coefficient vanishes automatically when |i| > n. -/
def V (n : ℕ) (i : ℤ) : ℤ := (2*n).choose (n + i.natAbs)

private theorem V_pos (n r : ℕ) :
    ((2*(n+1)).choose (n+1+(r+1)) : ℤ) =
      ((2*n).choose (n+r) : ℤ) + 2*((2*n).choose (n+(r+1)) : ℤ)
        + ((2*n).choose (n+(r+2)) : ℤ) := by
  rw [show 2*(n+1) = 2*n+1+1 by omega, show n+1+(r+1) = n+r+1+1 by omega,
    Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ',
    show n+(r+1) = n+r+1 by omega, show n+(r+2) = n+r+1+1 by omega]
  push_cast
  ring

theorem V_step (n : ℕ) (i : ℤ) :
    V (n+1) i = V n (i-1) + 2*V n i + V n (i+1) := by
  unfold V
  rcases lt_trichotomy i 0 with hi|hi|hi
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, i.natAbs = r+1 := ⟨i.natAbs-1, by omega⟩
    rw [hr, show (i-1).natAbs = r+2 by omega, show (i+1).natAbs = r by omega,
      V_pos]
    ring
  · subst i
    norm_num only [Int.natAbs_zero, zero_sub, Int.natAbs_neg, Int.natAbs_one,
      zero_add, Nat.add_zero]
    rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.choose_succ_succ',
      ← Nat.choose_symm_half, Nat.choose_succ_succ']
    push_cast
    ring
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, i.natAbs = r+1 := ⟨i.natAbs-1, by omega⟩
    rw [hr, show (i-1).natAbs = r by omega, show (i+1).natAbs = r+2 by omega,
      V_pos]

/-- Multiplication by (2+x+x⁻¹)((2+x+x⁻¹)−3)^2 = 2+x³+x⁻³. -/
theorem V_three (n : ℕ) (r : ℤ) :
    V (n+3) (3*r) - 6*V (n+2) (3*r) + 9*V (n+1) (3*r) =
      V n (3*(r-1)) + 2*V n (3*r) + V n (3*(r+1)) := by
  simp only [show n+3 = n+2+1 by omega, show n+2 = n+1+1 by omega, V_step]
  ring_nf

/-- Coefficient of u^k v^n in (1−3v)/((1−3v)^2−u v^3). -/
def D (n k : ℕ) : ℕ := 3^(n-3*k) * (n-k).choose (2*k)

theorem D_zero (n k : ℕ) (h : n < 3*k) : D n k = 0 := by
  unfold D
  rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]

theorem D_mono (n k : ℕ) : D n k ≤ D (n+1) k :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.choose_le_choose _ (by omega))

private theorem D_scale (n k a : ℕ) (ha : a ≤ 2) (hk : 3*k ≤ n) :
    (3 : ℤ)^(2-a) * D (n+1+a) (k+1) =
      (3 : ℤ)^(n-3*k) * ((n-k+a).choose (2*k+2) : ℤ) := by
  unfold D
  rw [show n+1+a-(k+1) = n-k+a by omega, show 2*(k+1) = 2*k+2 by omega]
  by_cases h : n-k+a < 2*k+2
  · simp [Nat.choose_eq_zero_of_lt h]
  · push_cast
    rw [← mul_assoc, ← pow_add, show 2-a+(n+1+a-3*(k+1)) = n-3*k by omega]

theorem D_step (n k : ℕ) :
    (D (n+3) (k+1) : ℤ) - 6*D (n+2) (k+1) + 9*D (n+1) (k+1) = D n k := by
  by_cases h : 3*k ≤ n
  · have h0 := D_scale n k 0 (by omega) h
    have h1 := D_scale n k 1 (by omega) h
    have h2 := D_scale n k 2 (by omega) h
    norm_num at h0 h1 h2
    rw [Nat.choose_succ_succ' (n-k+1) (2*k+1), Nat.choose_succ_succ',
      Nat.choose_succ_succ'] at h2
    rw [Nat.choose_succ_succ' (n-k) (2*k+1)] at h1
    conv_rhs => unfold D
    push_cast at *
    linear_combination h2 - 2*h1 + h0
  · rw [D_zero (n+3) _ (by omega), D_zero (n+2) _ (by omega),
      D_zero (n+1) _ (by omega), D_zero n _ (by omega)]
    simp

theorem D_const (n : ℕ) :
    (D (n+3) 0 : ℤ) - 6*D (n+2) 0 + 9*D (n+1) 0 = 0 := by
  simp only [D, mul_zero, Nat.sub_zero, Nat.choose_zero_right, mul_one, pow_add]
  push_cast
  ring

end XXZ.PhaseThreeCount.Three
