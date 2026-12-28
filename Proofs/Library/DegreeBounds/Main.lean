import Mathlib
import XXZ.Step37Defs
import XXZ.Step37Gram
import XXZ.Step37PairMoments
import XXZ.Step37Count
import XXZ.Step37Assemble
import XXZ.Step36SlaterData

/-! Step 37. The lower bound for the degree of the joint trace determinant (statement E).

`M n` (`Step37Defs`) is the degree of the trace determinant of the saturated order of the generic
joint algebra of the double-row transfer matrix of the open chain with `2n` sites at half filling.
The variable of the polynomials is `x = 2Δ`.

The two hypotheses are the finite-chain facts that the paper imports:

* `CoeffCommute n`: the coefficient matrices of the transfer matrix commute;
* `FullRank n`: the generic joint algebra has dimension `D = choose (2n) n` over `ℚ(x)`.

Everything else is proved in the `Step37*` modules:

* `degree_lower`: `2 * centralBinom (n - 2) * (n² + 6n - 12) ≤ M n`;
* `degree_lower_paper`: `D n (n - 1) (n² + 6n - 12) ≤ 2 (2n - 3) (2n - 1) M n`;
* `degree_lower_thirty_two`: `D L² ≤ 32 M n` with `L = 2n`;
* `degree_lower_real`: the same bound with the real numbers `dimR n` and `lengthR n` of the
  earlier steps;
* `exists_paper_polynomial`, `exists_paper_polynomial_delta`: the primitive integral trace
  determinant, in the variable `x` or in the variable `Δ`, has degree `M n`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step22 Step33 Step34 Step34.Modes Step36

/-- The degree bound: `M ≥ 2 H_*` with `2 H_* = 2 * centralBinom (n - 2) * (n² + 6n - 12)`. -/
theorem degree_lower (n : ℕ) (hn : 2 ≤ n) (h1 : CoeffCommute n) (h2 : FullRank n) :
    2 * Nat.centralBinom (n - 2) * (n ^ 2 + 6 * n - 12) ≤ M n := by
  obtain ⟨τ, hτ, hM⟩ := M_ge_observed n (by omega) h1 h2 (adjacentPairing n)
    (fun κ => runBound n κ + n * (n - 1) / 2) (fun s => run_le s)
  exact (count_le (adjacentPairing n) hn τ hτ).trans hM

/-- The bound in the form of the paper: `D n (n-1) (n² + 6n - 12) ≤ 2 (2n-3) (2n-1) M`. -/
theorem degree_lower_paper (n : ℕ) (hn : 2 ≤ n) (h1 : CoeffCommute n) (h2 : FullRank n) :
    (2*n).choose n * (n * (n - 1) * (n ^ 2 + 6 * n - 12))
      ≤ 2 * (2*n - 3) * (2*n - 1) * M n := by
  have h := degree_lower n hn h1 h2
  calc (2*n).choose n * (n * (n - 1) * (n ^ 2 + 6 * n - 12))
      = ((2*n).choose n * (n * (n - 1))) * (n ^ 2 + 6 * n - 12) := by ring
    _ = (4 * (2*n - 1) * (2*n - 3) * Nat.centralBinom (n - 2)) * (n ^ 2 + 6 * n - 12) := by
        rw [dim_relation hn]
    _ = 2 * (2*n - 3) * (2*n - 1) * (2 * Nat.centralBinom (n - 2) * (n ^ 2 + 6 * n - 12)) := by
        ring
    _ ≤ 2 * (2*n - 3) * (2*n - 1) * M n := Nat.mul_le_mul_left _ h

/-- `D L² ≤ 32 M` for every `n ≥ 2`, with `L = 2n`. This contains `M ≥ (1/32 - o(1)) D L²`,
with no error term. -/
theorem degree_lower_thirty_two (n : ℕ) (hn : 2 ≤ n) (h1 : CoeffCommute n) (h2 : FullRank n) :
    (2*n).choose n * (2*n) ^ 2 ≤ 32 * M n :=
  (thirty_two hn).trans (Nat.mul_le_mul_left 32 (degree_lower n hn h1 h2))

/-- The same bound with the real numbers `dimR n = D` and `lengthR n = L` of the earlier
steps. -/
theorem degree_lower_real (n : ℕ) (hn : 2 ≤ n) (h1 : CoeffCommute n) (h2 : FullRank n) :
    dimR n * lengthR n ^ 2 / 32 ≤ (M n : ℝ) := by
  have h := degree_lower_thirty_two n hn h1 h2
  have h' : (((2*n).choose n * (2*n) ^ 2 : ℕ) : ℝ) ≤ ((32 * M n : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  unfold dimR lengthR
  linarith

/-- The normalization of the paper: the primitive integral representative of the trace
determinant in the variable `x`, with positive leading coefficient, exists and has degree
`M n`. -/
theorem exists_paper_polynomial (n : ℕ) (h1 : CoeffCommute n) :
    ∃ (P : Polynomial ℤ) (c : ℚ), c ≠ 0 ∧ P.IsPrimitive ∧ 0 < P.leadingCoeff ∧
      P.map (Int.castRingHom ℚ) = C c * tracePoly n ∧ P.natDegree = M n := by
  obtain ⟨P, c, hc0, hprim, hlead, hmap, hdeg⟩ :=
    exists_primitive_integral _ (grm_tracePoly_ne_zero n h1)
  exact ⟨P, c, hc0, hprim, hlead, hmap, by rw [hdeg, M]⟩

/-- The same in the variable `Δ` (`x = 2Δ`): the degree is again `M n`. -/
theorem exists_paper_polynomial_delta (n : ℕ) (h1 : CoeffCommute n) :
    ∃ (P : Polynomial ℤ) (c : ℚ), c ≠ 0 ∧ P.IsPrimitive ∧ 0 < P.leadingCoeff ∧
      P.map (Int.castRingHom ℚ) = C c * (tracePoly n).comp (C 2 * X) ∧ P.natDegree = M n := by
  have h0 : tracePoly n ≠ 0 := grm_tracePoly_ne_zero n h1
  have hc : (tracePoly n).comp (C 2 * X) ≠ 0 := by
    intro h
    rcases Polynomial.comp_eq_zero_iff.mp h with h | ⟨-, h⟩
    · exact h0 h
    · have hd := congrArg Polynomial.natDegree h
      rw [natDegree_C_mul_X (2:ℚ) two_ne_zero, natDegree_C] at hd
      exact one_ne_zero hd
  obtain ⟨P, c, hc0, hprim, hlead, hmap, hdeg⟩ := exists_primitive_integral _ hc
  exact ⟨P, c, hc0, hprim, hlead, hmap, by rw [hdeg, natDegree_comp_two_mul, M]⟩

end XXZ.Step37
