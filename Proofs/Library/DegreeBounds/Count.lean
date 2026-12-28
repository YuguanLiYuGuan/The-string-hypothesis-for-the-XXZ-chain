import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Walls
import XXZ.Step37RunBound
import XXZ.Step37WallMoments
import XXZ.Step37PairMoments
import XXZ.Step37Pairs
import XXZ.Step37Frame
import XXZ.Step37DegSum

/-! Step 37. The combinatorial bookkeeping of the degree bound.

* `run_le`: the position sum of a site word is at least `runBound + n (n - 1) / 2`.
* `degSum_formula`: the total degree of a mode word in terms of its number of doubles and of the
  ranks of its doubles among the free pairs.
* `count_total`: the sum over the site words of the lower bounds for the position sums exceeds
  the sum over the mode words of the total degrees by `C(2n-4, n-2) (n² + 6n - 12)`.
* `count_le`: the same excess for any family of site words whose position sums are bounded by
  the total degrees.

Auxiliary declarations carry the prefix `cnt_`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

theorem run_le (s : Word n) : runBound n (domainWallCount s) + n * (n - 1) / 2 ≤ posSum s := by
  have h := asc_bound s
  rw [← runBound_eq] at h
  exact_mod_cast h

/-- The arithmetic behind `degSum_formula`. -/
theorem cnt_arith (n k b d S : ℕ) (hn : k + 2 * b = n)
    (h1 : 2 * d = k * (k - 1) + 4 * (k * b) + 2 * b ^ 2 + 4 * S) :
    2 * d + 2 * (b * (b - 1)) = n * (n - 1) + 4 * S := by
  subst hn
  have e1 := dgs_mul_pred k
  have e2 := dgs_mul_pred b
  have e3 := dgs_mul_pred (k + 2 * b)
  nlinarith [h1, e1, e2, e3]

theorem degSum_formula (p : Pairing n) (w : Word n) :
    2 * degSum p w + 2 * ((doubles p w).card * ((doubles p w).card - 1))
      = n * (n - 1) + 4 * ∑ i ∈ doubles p w, freeRank p w i :=
  cnt_arith n _ _ _ _ (card_decomp p w) (frm_two_mul_degSum p w)

/-- The arithmetic behind `count_total`. -/
theorem cnt_total_arith (A Hs Bq X Y Z : ℕ) (hA : 2 * (A : ℤ) = (X : ℤ)) (hB : Bq = Y)
    (hf : (X : ℤ) - 2 * (Y : ℤ) = (Z : ℤ)) :
    2 * ((A + Hs) - (Bq + Hs)) = Z := by
  omega

/-- Twice the sum of the run bounds over all site words. -/
theorem cnt_sum_runBound (hn : 2 ≤ n) :
    2 * ((∑ s : Word n, runBound n (domainWallCount s) : ℕ) : ℤ) =
      (((n + 4) * (n - 1) * Nat.centralBinom (n - 1) : ℕ) : ℤ) := by
  rw [Nat.cast_sum, Finset.sum_congr rfl fun s _ => runBound_eq s]
  exact sum_ascBound hn

theorem count_total (p : Pairing n) (hn : 2 ≤ n) :
    2 * ((∑ s : Word n, (runBound n (domainWallCount s) + n * (n - 1) / 2)) - ∑ q : Word n, degSum p q)
      = 2 * Nat.centralBinom (n - 2) * (n ^ 2 + 6 * n - 12) := by
  rw [sum_degSum p, Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact cnt_total_arith _ _ _ _ _ _ (cnt_sum_runBound hn) (sum_doubles_sq p hn) (final_count hn)

theorem count_le (p : Pairing n) (hn : 2 ≤ n) (τ : Word n → Word n)
    (h : ∑ i, posSum (τ i) ≤ ∑ q : Word n, degSum p q) :
    2 * Nat.centralBinom (n - 2) * (n ^ 2 + 6 * n - 12)
      ≤ 2 * ((∑ s : Word n, (runBound n (domainWallCount s) + n * (n - 1) / 2)) - ∑ i, posSum (τ i)) :=
  (count_total p hn).symm.le.trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left h _))

end XXZ.Step37
