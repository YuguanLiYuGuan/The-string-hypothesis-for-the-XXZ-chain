import XXZ.Paper93BJWalk
import XXZ.Paper93BJWDecomp

/-!
# Strict positivity of the triangular counts

For endpoint 2*r*s only even passage counts 2*k can contribute. To
reach 2*r the signs of the completed passages require k ≥ r. The
passages themselves take at least 2*k*s steps. These are exactly the two
endpoints of the summation interval in PhaseThreeCount.Rows.

Reindexing uses Finset.sum_of_injOn in leanprover-community/mathlib4,
Apache-2.0, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

open Finset
namespace XXZ.Paper93B.Walk
variable {s n r : ℕ}

/-- Every omitted summand is zero, including the odd indices. -/
private theorem missing (hs : 2 ≤ s) (j : ℕ)
    (hj : j ∉ (fun k : ℕ => 2 * k) '' (↑(Icc r (n / s)) : Set ℕ)) :
    W j (2 * (r : ℤ)) * V s (2*n) 0 j = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 2*k ∨ j = 2*k + 1 := ⟨j / 2, by omega⟩
  rcases hk with rfl | rfl
  · by_cases hr : r ≤ k
    · have h : n < k*s := by
        by_contra! h
        exact hj ⟨k, mem_Icc.mpr ⟨hr, (Nat.le_div_iff_mul_le (by omega)).mpr h⟩, rfl⟩
      have he : 2*n < 2*k*s + 0 := by rw [mul_assoc]; omega
      rw [V_support hs he, mul_zero]
    rw [even, ite_eq_right hr, zero_mul]
  rw [odd, zero_mul]

private theorem row_sum (hs : 2 ≤ s) (n r : ℕ) :
    (∑ k ∈ Icc r (n / s), (2*k).choose (k-r) * V s (2*n) 0 (2*k)) =
      ∑ j ∈ range (2*n+1), W j (2 * (r : ℤ)) * V s (2*n) 0 j := by
  refine sum_of_injOn (fun k : ℕ => 2*k) ?_ ?_ (fun j _ hj => missing hs j hj) ?_
  · intro a _ b _ hab
    change 2 * a = 2 * b at hab
    omega
  · intro k hk
    have h := (mem_Icc.mp hk).2.trans (Nat.div_le_self n s)
    exact mem_range.mpr (show 2*k < 2*n+1 by omega)
  intro k hk
  rw [even, ite_eq_left (mem_Icc.mp hk).1]

theorem rows (hs : 2 ≤ s) :
    PhaseThreeCount.Rows n s (fun k => V s (2*n) 0 (2*k)) := by
  intro r hr
  have hr' := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mp hr
  rw [row_sum hs n r, ← at_zero hs, mul_assoc, ← Nat.cast_mul, even, ite_eq_left hr']

/-- Uniqueness transfers strict positivity to every solution of the
triangular system on the full admissible range, including k = 0. -/
theorem rows_pos {a : ℕ → ℕ} (hs : 2 ≤ s) (h : PhaseThreeCount.Rows n s a)
    (k : ℕ) (hk : k*s ≤ n) : 0 < a k := by
  rw [h.unique (rows hs) k ((Nat.le_div_iff_mul_le (by omega)).mpr hk)]
  exact full_pos hs hk

end XXZ.Paper93B.Walk
