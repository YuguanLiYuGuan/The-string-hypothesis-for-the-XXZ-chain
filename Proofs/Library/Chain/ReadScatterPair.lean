import ReadScatterDomain
import ReadScatterFactors

/-! Summing the phases instead of subtracting them leaves the whole quotient
unchanged in the easy plane. The pair identities below hold at every real x. -/
noncomputable section
open Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Scatter
open Raw Scat

variable {n m : ℕ}

/-- Both numerator and denominator change by the same nonzero sign. -/
theorem phase_quotient (t φ : ℝ) (k j : ℤ) (z : ℂ) :
    shift phiH t (φ + k * π) j z / shift phiH t (φ + k * π) (-j) z =
      shift phiH t (φ - k * π) j z / shift phiH t (φ - k * π) (-j) z := by
  have hc : (Real.cos (k * π) : ℂ) ≠ 0 := by
    rw [Real.cos_int_mul_pi]
    exact_mod_cast (zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0))
  have H : ∀ i, shift phiH t (φ + k * π) i z =
      Real.cos (k * π) * shift phiH t (φ - k * π) i z := by
    intro i
    unfold shift phiH
    rw [show (z + ((φ + k * π : ℝ) : ℂ) * Complex.I + i * (t * Complex.I)) / 2 =
        (z + ((φ - k * π : ℝ) : ℂ) * Complex.I + i * (t * Complex.I)) / 2 +
          ((k * π : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_int_mul_pi]
    simp [mul_comm]
  rw [H, H, mul_div_mul_left _ _ hc]

theorem pair_line (hm : 1 ≤ m) (hmn : m ≤ n) (x : ℝ) :
    ∃ F, Pair phiR 1 0 0 n m F x (rawB phiR 1 n m 0 0 x) := by
  choose F hF using fun j => line j x
  refine ⟨_, product (by unfold phiR; fun_prop) phiR_nontrivial hm hmn (F := F) ?_ ?_⟩
  · simpa using hF
  · simp

theorem pair_circle {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (hmn : m ≤ n) (x : ℝ) :
    ∃ F, Pair phiT t 0 0 n m F x (rawB phiT t n m 0 0 x) := by
  choose F hF using fun j => circle ht j x
  refine ⟨_, product (by unfold phiT; fun_prop) phiT_nontrivial hm hmn (F := F) ?_ ?_⟩
  · simpa using hF
  · simp

theorem pair_plane (t : ℝ) (k l : ℤ) (hm : 1 ≤ m) (hmn : m ≤ n) (x : ℝ) :
    ∃ F, Pair phiH t (k * π) (l * π) n m F x (rawB phiH t n m (k * π) (l * π) x) := by
  choose F hF using fun j => plane t (k-l) j x
  refine ⟨_, product (by unfold phiH; fun_prop) phiH_nontrivial hm hmn (F := F) ?_ ?_⟩
  · rw [show k * π - l * π = ((k-l : ℤ) : ℝ) * π by push_cast; ring]
    exact hF
  · intro j
    rw [rawA_shift, rawA_shift, funext (phase_quotient t (k * π) l j)]

#print axioms phase_quotient
#print axioms pair_line
#print axioms pair_circle
#print axioms pair_plane
end XXZ.AnnalsGibbs.TBA.Scatter
end
