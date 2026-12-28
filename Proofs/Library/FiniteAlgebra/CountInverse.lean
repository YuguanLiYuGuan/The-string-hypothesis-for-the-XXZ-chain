import XXZ.PhaseThreeCount
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-! Step 61, equation (3). Applying Pascal's rule twice gives the
Chebyshev expansion of (2+2x)^k without adjoining Laurent variables.
All identities hold in the polynomial ring, so uniqueness follows
by taking coefficients on the left. -/

noncomputable section
open Finset Polynomial
open Polynomial.Chebyshev (T T_one T_neg T_mul_T)
namespace XXZ.PhaseThreeCount

variable {n s : ℕ} {t : ℕ → ℕ} {R : Type*} [CommRing R]

private theorem pascal (f : ℕ → R) (k : ℕ) :
    ∑ i ∈ range (k + 2), ((k + 1).choose i : R) * f i =
      (∑ i ∈ range (k+1), (k.choose i : R) * f i) +
        ∑ i ∈ range (k+1), (k.choose i : R) * f (i+1) :=
  sum_choose_succ_mul (fun i _ => f i) k

/-- Before pairing the terms with indices i and 2k−i. -/
theorem choose_chebyshev (x : R) (k : ℕ) :
    ∑ i ∈ range (2*k+1), ((2*k).choose i : R) * (T R ((i : ℤ)-k)).eval x =
      (2+2*x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, pow_succ, ← ih, sum_mul,
      pascal (fun i => (T R ((i : ℤ)-(k+1 : ℕ))).eval x) (2*k+1),
      pascal (fun i => (T R ((i : ℤ)-(k+1 : ℕ))).eval x) (2*k),
      pascal (fun i => (T R (((i+1 : ℕ) : ℤ)-(k+1 : ℕ))).eval x) (2*k),
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show ((i : ℤ)-(k+1 : ℕ)) = (i : ℤ)-k-1 by omega,
      show (((i+1 : ℕ) : ℤ)-(k+1 : ℕ)) = (i : ℤ)-k by omega,
      show (((i+1+1 : ℕ) : ℤ)-(k+1 : ℕ)) = (i : ℤ)-k+1 by omega]
    have h := congrArg (eval x) (T_mul_T R ((i : ℤ)-k) 1)
    rw [eval_add, eval_mul, eval_mul, T_one, eval_X, eval_ofNat] at h
    linear_combination -((2*k).choose i : R) * h

private def weight (x : R) (r : ℕ) : R :=
  if r = 0 then 1 else 2 * (T R r).eval x

private theorem paired (x : R) (k : ℕ) :
    ∑ r ∈ range (k+1), weight x r * ((2*k).choose (k+r) : R) =
      (2+2*x)^k := by
  rw [← choose_chebyshev x]
  let f : ℕ → R := fun i => ((2*k).choose i : R) * (T R ((i : ℤ)-k)).eval x
  change _ = ∑ i ∈ range (2*k+1), f i
  rw [show 2*k+1 = k+(k+1) by omega, sum_range_add f,
    ← sum_range_reflect f k, sum_range_succ' (fun r => f (k+r)) k,
    ← add_assoc, ← sum_add_distrib, sum_range_succ']
  refine congrArg₂ (· + ·) (sum_congr rfl fun r hr => ?_) ?_
  · have hr' := mem_range.mp hr
    dsimp only [weight, f]
    rw [show (((k-1-r : ℕ) : ℤ)-k) = -((r+1 : ℕ) : ℤ) by omega,
      show (((k+(r+1) : ℕ) : ℤ)-k) = ((r+1 : ℕ) : ℤ) by omega, T_neg,
      Nat.choose_symm_of_eq_add (show 2*k = k-1-r + (k+(r+1)) by omega)]
    simp only [Nat.add_one_ne_zero, ite_false]
    ring
  · simp [weight, f]

private theorem paired_extended (x : R) (k K : ℕ) (hk : k ≤ K) :
    ∑ r ∈ range (K+1), weight x r * ((2*k).choose (k+r) : R) =
      (2+2*x)^k := by
  rw [← paired x k]
  symm
  refine sum_subset (range_mono (by omega)) fun r _ hr => ?_
  rw [mem_range] at hr
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Equation (3) after substituting u = 2+2x. Take x = (u−2)/2
over a field in which 2 is invertible. The sum runs from r+1 = 1 to K. -/
theorem Rows.inversion (h : Rows n s t) (x : R) :
    ∑ k ∈ range (n / s + 1), (t k : R) * (2+2*x)^k =
      ((2*n).choose n : R) + 2 * ∑ r ∈ range (n / s),
        ((2*n).choose (n-(r+1)*s) : R) * (T R (r+1 : ℕ)).eval x := by
  calc
    _ = ∑ k ∈ range (n / s + 1), (t k : R) *
        ∑ r ∈ range (n / s + 1), weight x r * ((2*k).choose (k+r) : R) := by
      refine sum_congr rfl fun k hk => ?_
      rw [paired_extended x k _ (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = _ := by
      rw [← h.weighted (weight x), sum_range_succ', add_comm, mul_sum]
      refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun r _ => ?_)
      · simp [weight]
      · simp only [weight, Nat.add_one_ne_zero, ite_false]
        ring

/-- Any two lists of nonnegative counts satisfying (2) coincide
through k = K. There is no conclusion about the unused entries k > K. -/
theorem Rows.unique {t' : ℕ → ℕ} (h : Rows n s t) (h' : Rows n s t')
    (k : ℕ) (hk : k ≤ n / s) : t k = t' k := by
  let x : ℚ[X] := C (1/2) * (X-2)
  have hx : 2 + 2*x = X := by
    have h2 : (2 : ℚ[X]) * C (1/2) = 1 := by
      rw [← C_ofNat, ← C_mul]
      norm_num
    dsimp [x]
    rw [← mul_assoc, h2, one_mul]
    ring
  have eq := (h.inversion x).trans (h'.inversion x).symm
  rw [hx] at eq
  have hc := congrArg (fun f : ℚ[X] => f.coeff k) eq
  have hmem := mem_range.mpr (Nat.lt_succ_of_le hk)
  simp only [finsetSum_coeff, ← C_eq_natCast, coeff_C_mul_X_pow, sum_ite_eq,
    hmem, ite_true] at hc
  exact_mod_cast hc

end XXZ.PhaseThreeCount
