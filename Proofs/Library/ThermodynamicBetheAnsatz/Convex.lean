import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Sequences with nonnegative second differences.

The manuscript derives uniqueness for the infinite tables from the
survival probability of a simple random walk killed at zero.  The only
information used there is that a sequence D with D 0 ≤ 0 and
2 D (n+1) ≤ D n + D (n+2) satisfies n D k ≤ k D n for k ≤ n.  A bounded
sequence, or one with sublinear growth, is therefore nonpositive.
-/

namespace XXZ.AnnalsGibbs.TBA

variable {D : ℕ → ℝ}

/-- The quotients D n / n increase. -/
theorem step_mul_le (h0 : D 0 ≤ 0) (hc : ∀ n, 2 * D (n+1) ≤ D n + D (n+2)) (n : ℕ) :
    (n + 1 : ℝ) * D n ≤ n * D (n+1) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h := hc n
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n + 1)]

theorem mul_le_mul_of_convex (h0 : D 0 ≤ 0) (hc : ∀ n, 2 * D (n+1) ≤ D n + D (n+2))
    {k n : ℕ} (hkn : k ≤ n) : (n:ℝ) * D k ≤ k * D n := by
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hkn ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : k = 0 := by omega
      simpa using h0
    · have hp : (0:ℝ) < n := by exact_mod_cast hn
      have hs := step_mul_le h0 hc n
      have hk : (0:ℝ) ≤ k := k.cast_nonneg
      have h₁ := mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ n + 1)
      have h₂ := mul_le_mul_of_nonneg_left hs hk
      refine le_of_mul_le_mul_left ?_ hp
      push_cast
      nlinarith

/-- Sublinear growth along some sequence of rows already suffices. -/
theorem nonpos_of_sublinear (h0 : D 0 ≤ 0) (hc : ∀ n, 2 * D (n+1) ≤ D n + D (n+2))
    (hs : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, D n ≤ ε * n) (k : ℕ) : D k ≤ 0 := by
  by_contra! hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact absurd h0 hk.not_ge
  have hkp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  obtain ⟨n, hn, hd⟩ := hs (D k / (2 * k)) (by positivity) (max k 1)
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  have hnp : (0:ℝ) < n := by exact_mod_cast (le_max_right k 1).trans hn
  have h := (mul_le_mul_of_convex h0 hc hkn).trans (mul_le_mul_of_nonneg_left hd hkp.le)
  have he : (k:ℝ) * (D k / (2 * k) * n) = n * D k / 2 := by
    field_simp
  rw [he] at h
  nlinarith [mul_pos hnp hk]

theorem nonpos_of_bounded (h0 : D 0 ≤ 0) (hc : ∀ n, 2 * D (n+1) ≤ D n + D (n+2))
    {M : ℝ} (hM : ∀ n, D n ≤ M) (k : ℕ) : D k ≤ 0 := by
  refine nonpos_of_sublinear h0 hc (fun ε hε N => ?_) k
  obtain ⟨m, hm⟩ := exists_nat_ge (M / ε)
  refine ⟨max N m, le_max_left _ _, (hM _).trans ?_⟩
  rw [div_le_iff₀ hε] at hm
  refine hm.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right N m) hε.le

/-- The only bounded solution of the constant equation with zero boundary value. -/
theorem eq_zero_of_harmonic (h0 : D 0 = 0) (hc : ∀ n, 2 * D (n+1) = D n + D (n+2))
    {M : ℝ} (hM : ∀ n, |D n| ≤ M) (k : ℕ) : D k = 0 := by
  refine le_antisymm (nonpos_of_bounded h0.le (fun n => (hc n).le)
    (fun n => (le_abs_self _).trans (hM n)) k) ?_
  have := nonpos_of_bounded (D := fun n => -D n) (by simp [h0])
    (fun n => by linarith [hc n])
    (fun n => (neg_le_abs _).trans (hM n)) k
  simpa using this

#print axioms mul_le_mul_of_convex
#print axioms nonpos_of_sublinear
#print axioms nonpos_of_bounded
#print axioms eq_zero_of_harmonic
end XXZ.AnnalsGibbs.TBA
