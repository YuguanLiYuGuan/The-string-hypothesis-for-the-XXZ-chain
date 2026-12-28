import XXZ.Paper93BCentreSpecialization

/-!
# Exponents in the two-input resultant recurrence

For positive j, write the binomial factor as choose (m+n) (j+n).
By symmetry this is choose (m+n) (m-j) for j ≤ m. It vanishes otherwise,
including on the axis m = 0. The case of negative j interchanges m and n.
-/

noncomputable section
open Finset
namespace XXZ.Paper93B.Centre

def uPower (m n j : ℕ) : ℤ :=
  if m ≤ j+n then (m+n).choose (j+n) else 0

def vPower (m n j : ℕ) : ℤ :=
  if m < j+n then -((m+n).choose (j+n) : ℤ) else 0

def zPower (m n j : ℕ) : ℤ :=
  ((j+n-m : ℕ) : ℤ) * (m+n).choose (j+n)

theorem power_axes (m n j : ℕ) (hj : 0 < j) :
    uPower m 0 j = (if j = m then 1 else 0) ∧ vPower m 0 j = 0 ∧ zPower m 0 j = 0 ∧
    uPower 0 n j = 0 ∧ vPower 0 n j = 0 ∧ zPower 0 n j = 0 := by
  have hz : n.choose (j+n) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [uPower, vPower, zPower, Nat.zero_add, Nat.add_zero, hz, Nat.cast_zero,
    neg_zero, mul_zero, ite_self, and_true]
  rcases lt_trichotomy j m with h|h|h
  · simp [h.not_ge, h.ne, Nat.sub_eq_zero_of_le h.le]
    intro; omega
  · simp [h]
  · simp [h.ne', Nat.choose_eq_zero_of_lt h]

/-- For m+1,n+1 the two smaller dimensions are choose (m+n+1) m
    and choose (m+n+1) (m+1). The two recurrences here are the
    exponents of H_j in the constant terms of A and B. -/
theorem power_recursion (m n j : ℕ) :
    uPower (m+1) (n+1) j =
      (if m = j+n then ((m+n+1).choose m : ℤ) else 0) +
        uPower (m+1) n j - vPower m (n+1) j ∧
    vPower (m+1) (n+1) j =
      (if m = j+n then ((m+n+1).choose (m+1) : ℤ) else 0) +
        vPower m (n+1) j - uPower (m+1) n j := by
  have hm : m+1+n = m+n+1 := by omega
  simp only [uPower, vPower, ← Nat.add_assoc, hm, Nat.choose_succ_succ' (m+n+1) (j+n),
    Nat.cast_add]
  rcases lt_trichotomy m (j+n) with h|h|h
  · simp only [ite_eq_left (Nat.succ_le_of_lt h), ite_eq_left (by omega : m+1 ≤ j+n+1),
      ite_eq_left (by omega : m+1 < j+n+1), ite_eq_left (by omega : m < j+n+1), ite_eq_right h.ne]
    constructor <;> ring
  · subst m
    simp
  · simp [h.ne', Nat.not_le_of_lt h, Nat.not_lt_of_le h.le]

/-- The two additional resultant factors contribute v and u respectively. -/
theorem resultant_power_recursion (m n j : ℕ) :
    zPower (m+1) (n+1) j = zPower m (n+1) j + zPower (m+1) n j +
      vPower m (n+1) j + uPower (m+1) n j := by
  have hm : m+1+n = m+n+1 := by omega
  simp only [uPower, vPower, zPower, ← Nat.add_assoc, hm,
    Nat.choose_succ_succ' (m+n+1) (j+n), Nat.cast_add, Nat.add_sub_add_right]
  rcases lt_trichotomy m (j+n) with h|h|h
  · have h₁ : j+n+1-m = j+n-m+1 := by omega
    have h₂ : ((j+n-(m+1) : ℕ):ℤ) = ((j+n-m : ℕ):ℤ)-1 := by omega
    rw [h₁, h₂, ite_eq_left (by omega : m < j+n+1), ite_eq_left (by omega : m+1 ≤ j+n)]
    push_cast
    ring
  · subst m
    simp
  · simp [Nat.sub_eq_zero_of_le (by omega : j+n+1 ≤ m), Nat.sub_eq_zero_of_le h.le,
      Nat.sub_eq_zero_of_le (by omega : j+n ≤ m+1), Nat.not_le_of_lt h, Nat.not_lt_of_le h.le]

theorem balanced_power (k j : ℕ) (hj : j ≤ k) :
    zPower k k j = (j : ℤ) * (2*k).choose (k-j) := by
  have h : (2*k).choose (k-j) = (2*k).choose (j+k) := by
    rw [← Nat.choose_symm (show k-j ≤ 2*k by omega), show 2*k-(k-j) = j+k by omega]
  rw [zPower, Nat.add_sub_cancel, ← two_mul, h]

private theorem sign_even (m n : ℕ) :
    2 * (m*n*(m+n).choose m / 2) = m*n*(m+n).choose m := by
  apply Nat.two_mul_div_two_of_even
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n =>
      have h : (m+n+1).choose m * (n+1) = (m+n).choose m * (m+n+1) := by
        rw [Nat.choose_mul_succ_eq, show m+n+1-m = n+1 by omega]
      have he : (m+1)*(n+1)*(m+1+(n+1)).choose (m+1) =
          (m+n+1)*((m+n+1)+1)*(m+n).choose m := by
        rw [show m+1+(n+1) = m+n+1+1 by omega]
        calc
          _ = ((m+n+1)+1).choose (m+1) * (m+1) * (n+1) := by ring
          _ = _ := by rw [← Nat.add_one_mul_choose_eq, mul_assoc, h]; ring
      rw [he]
      exact (Nat.even_mul_succ_self _).mul_right _

/-- Equality of the integers in the exponents of the resultant signs. -/
theorem sign_recursion (m n : ℕ) :
    (m+1) * (m+n+1).choose (m+1) +
      m*(n+1)*(m+n+1).choose m / 2 +
      (m+1)*n*(m+n+1).choose (m+1) / 2 =
        (m+1)*(n+1)*(m+n+1+1).choose (m+1) / 2 := by
  have ha := sign_even m (n+1)
  have hb := sign_even (m+1) n
  have hc := sign_even (m+1) (n+1)
  rw [show m+(n+1) = m+n+1 by omega] at ha
  rw [show m+1+n = m+n+1 by omega] at hb
  rw [show m+1+(n+1) = m+n+1+1 by omega] at hc
  rw [Nat.choose_succ_succ' (m+n+1) m] at hc ⊢
  have hd := Nat.choose_succ_right_eq (m+n+1) m
  rw [show m+n+1-m = n+1 by omega] at hd
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add, mul_add, ha, hb, hc]
  nlinarith only [hd]

open Polynomial Filter
open scoped Topology

/-- Simultaneous interchange of the inputs and x ↦ −x negates the numerator.
    Thus division by x gives the same output at any nonzero parameter. -/
theorem two_swap (m n : ℕ) (x : ℂ) (A B : ℂ[X]) :
    twoNumerator n m (-x) B A = -twoNumerator m n x A B := by
  simp only [twoNumerator, map_sub, map_neg]
  ring

/-- Combine the factors H_j and H_{−j} at equal degrees. -/
theorem balanced_product (k : ℕ) (x : ℂ) :
    (∏ j ∈ Icc 1 k, (x / (x - (j:ℂ))) ^ zPower k k j *
          (x / (x + (j:ℂ))) ^ zPower k k j) =
    ∏ j ∈ Icc 1 k, (x^2 / (x^2 - (j:ℂ)^2)) ^ (j*(2*k).choose (k-j)) := by
  refine prod_congr rfl fun j hj => ?_
  have he : zPower k k j = ((j * (2*k).choose (k-j) : ℕ) : ℤ) := by
    rw [balanced_power k j (mem_Icc.mp hj).2, Nat.cast_mul]
  rw [he, zpow_natCast, zpow_natCast, ← mul_pow, div_mul_div_comm,
    ← sq, sq_sub_sq, mul_comm (x + (j:ℂ))]

theorem balanced_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun x : ℂ => (-1:ℂ) ^ (k^2 * k.centralBinom / 2) *
      (∏ j ∈ Icc 1 k, (x / (x - (j:ℂ))) ^ zPower k k j *
        (x / (x + (j:ℂ))) ^ zPower k k j) / x^(k * k.centralBinom)) (𝓝[≠] 0)
      (𝓝 ((Rational.Z k : ℂ)⁻¹)) := by
  simp_rw [balanced_product]
  exact specialization_constant hk

end XXZ.Paper93B.Centre
end
