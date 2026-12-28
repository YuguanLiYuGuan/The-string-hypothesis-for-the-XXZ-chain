import XXZ.PhaseThreePrimitiveTQCharge

/-! Coefficient recursion for the normalized operator TQ identity.
Adapted from the project's Lean 4.19 PhysicalBaxterOperatorRecursion
(leftFactor through unique) to rational q, using the actual transfer
coefficients of Step 37. The finite triangular system is distinguished
from the full polynomial identity. -/

noncomputable section
open Polynomial Matrix Filter
namespace XXZ.Step61.Fixed.Comparison

variable {n : ℕ} {q : ℚ}

/-- At a rational parameter the only possible exceptional values are
zero and the two rational roots of unity. -/
def Regular (q : ℚ) : Prop := q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1

theorem eventually_regular : ∀ᶠ q : ℚ in cofinite, Regular q := by
  have hn (a : ℚ) : ∀ᶠ q : ℚ in cofinite, q ≠ a := by simp
  exact (hn 0).and ((hn 1).and (hn (-1)))

variable {R : Type} [CommRing R]

def leftFactor (L : ℕ) (q : R) : R[X] :=
  (1 + C q * X) * (1 - C (q^3) * X)^(2*L+1)

def rightFactor (L : ℕ) (q : R) : R[X] :=
  (1 + C (q^3) * X) * (1 - C q * X)^(2*L+1)

def pivot (q : R) (k : ℕ) : R := (1-(q^2)^k)^2

theorem Regular.pivot_ne (h : Regular q) {k : ℕ} (hk : 0 < k) :
    pivot q k ≠ 0 := by
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro he
  have he' := (pow_eq_one_iff_of_nonneg (sq_nonneg q) hk.ne').mp he.symm
  rcases (pow_eq_one_iff_of_ne_zero (by decide : 2 ≠ (0 : ℕ))).mp he' with hq|hq
  · exact h.2.1 hq
  · exact h.2.2 hq.1

def scalar (L : ℕ) (q : R) (k i : ℕ) : R :=
  (leftFactor L q).coeff (k-i) + (q^4)^i * (rightFactor L q).coeff (k-i)

def term (n : ℕ) (q : ℚ) (k i : ℕ) : Sq n ℚ :=
  ((q^2)^i) • charge n (k-i) q - scalar (2*n) q k i • 1

def coefficient (n : ℕ) (q : ℚ) (k : ℕ) : Sq n ℚ :=
  match k with
  | 0 => 1
  | j+1 => (pivot q (j+1))⁻¹ • ∑ i : Fin (j+1),
      term n q (j+1) i.val * coefficient n q i.val
termination_by k
decreasing_by exact i.isLt

def MatchesThrough (q : ℚ) (B : ℕ → Sq n ℚ) (N : ℕ) : Prop :=
  B 0 = 1 ∧ ∀ k, k ≤ N → ∑ i : Fin (k+1), term n q k i.val * B i.val = 0

theorem diagonalTerm (n : ℕ) (h : Regular q) (k : ℕ) :
    term n q k k = -(pivot q k) • 1 := by
  have hp : (q^4)^k = ((q^2)^k)^2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    omega
  simp only [term, Nat.sub_self, charge_zero n h.1, smul_smul, scalar, leftFactor,
    rightFactor, coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_add, eval_sub,
    eval_one, eval_C, eval_X, mul_zero, one_pow, add_zero, sub_zero, mul_one,
    ← sub_smul, hp]
  congr 1
  unfold pivot
  ring

theorem splitRow (h : Regular q) (B : ℕ → Sq n ℚ) (k : ℕ) :
    (∑ i : Fin (k+1), term n q k i.val * B i.val) =
    (∑ i : Fin k, term n q k i.val * B i.val) - pivot q k • B k := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, diagonalTerm n h, smul_mul_assoc, one_mul, neg_smul, neg_mul,
    sub_eq_add_neg]
  rfl

theorem satisfies (n : ℕ) (h : Regular q) (N : ℕ) :
    MatchesThrough q (coefficient n q) N := by
  refine ⟨by rw [coefficient], fun k _ => ?_⟩
  rw [splitRow h]
  cases k with
  | zero => simp [pivot]
  | succ j =>
    rw [show coefficient n q (j+1) = (pivot q (j+1))⁻¹ • ∑ i : Fin (j+1),
      term n q (j+1) i.val * coefficient n q i.val by rw [coefficient]]
    rw [smul_smul, mul_inv_cancel₀ (h.pivot_ne (Nat.succ_pos _)), one_smul, sub_self]

theorem MatchesThrough.eq {N : ℕ} (h : Regular q) {B : ℕ → Sq n ℚ}
    (rows : MatchesThrough q B N) : ∀ k ≤ N, B k = coefficient n q k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero => rw [coefficient,rows.1]
    | succ j =>
      have e := rows.2 (j+1) hk
      rw [splitRow h, sub_eq_zero] at e
      rw [coefficient]
      have congrSum : (∑ i : Fin (j+1), term n q (j+1) i.val * B i.val) =
          ∑ i : Fin (j+1), term n q (j+1) i.val * coefficient n q i.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ih i i.isLt (le_trans i.isLt.le hk)]
      rw [← congrSum,e,smul_smul,inv_mul_cancel₀ (h.pivot_ne (Nat.succ_pos _)),one_smul]

theorem coefficient_mem (n k : ℕ) (q : ℚ) :
    coefficient n q k ∈ transferAlgebra n (q+q⁻¹) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [coefficient]; exact one_mem _
    | succ j =>
      rw [coefficient]
      apply Subalgebra.smul_mem
      apply Subalgebra.sum_mem
      intro i _
      apply Subalgebra.mul_mem _ _ (ih i i.isLt)
      exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (charge_mem n _ q) _)
        (Subalgebra.smul_mem _ (one_mem _) _)

end XXZ.Step61.Fixed.Comparison
