import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Step 60, literature §1, (1)–(2). Start the cycle at site 1.
Two identities propagate the second-order equation from opposite ends
of a finite interval. They involve no division by the coefficients,
and their endpoint terms cancel also when the period is 2. -/

noncomputable section
open Finset
namespace XXZ.Step60.Cycle

/-- The recurrence (1) starting at i, with the new factor on the right. -/
def F {R : Type*} [Ring R] [Module ℂ R] (τ : ℕ → R) (a d : ℕ → ℂ) (i : ℕ) : ℕ → R
  | 0 => 1
  | 1 => τ i
  | m+2 => F τ a d i (m+1) * τ (i+m+1) - (d (i+m) * a (i+m+1)) • F τ a d i m

theorem F_step {R : Type*} [Ring R] [Module ℂ R] (τ : ℕ → R) (a d : ℕ → ℂ) (i m : ℕ) :
    F τ a d i (m+2) = F τ a d i (m+1) * τ (i+m+1) - (d (i+m) * a (i+m+1)) • F τ a d i m := by
  rw [F]

variable (τ a d y : ℕ → ℂ)
    (he : ∀ j, τ (j+1)*y (j+1) = a (j+1)*y j + d (j+1)*y (j+2))
include he

theorem right_end (m : ℕ) :
    F τ a d 1 (m+1)*y (m+1) - d (m+1)*F τ a d 1 m*y (m+2) =
      (∏ j ∈ range (m+1), a (j+1))*y 0 := by
  induction m with
  | zero =>
    simp [F]
    linear_combination he 0
  | succ m h =>
    rw [F_step τ a d 1 m,smul_eq_mul,prod_range_succ]
    rw [show 1+m = m+1 by omega]
    linear_combination F τ a d 1 (m+1) * he (m+1) + a (m+2) * h

theorem left_end (m : ℕ) :
    F τ a d 1 (m+1)*y 1 - a 1 * F τ a d 2 m * y 0 =
      (∏ j ∈ range (m+1), d (j+1))*y (m+2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [F]
    linear_combination he 0
  | one =>
    rw [prod_range_succ]
    simp only [F,prod_range_one,smul_eq_mul,mul_one]
    linear_combination τ 2 * he 0 + d 1 * he 1
  | more m h k =>
    rw [F_step τ a d 1 (m+1),F_step τ a d 2 m,smul_eq_mul,smul_eq_mul,prod_range_succ,
      prod_range_succ (fun j => d (j+1)) (m+1)]
    rw [prod_range_succ] at k
    rw [show 1+(m+1) = m+2 by omega,show 2+m = m+2 by omega]
    linear_combination τ (m+3) * k - d (m+2)*a (m+3)*h +
      (∏ j ∈ range (m+1), d (j+1))*d (m+2)*he (m+2)

omit he in
theorem scalar {s : ℕ} (hs : 2 ≤ s) (τ a d y : ℕ → ℂ)
    (hy : y 0 ≠ 0) (hp : ∀ j, y (j+s) = y j)
    (he : ∀ j, τ (j+1)*y (j+1) = a (j+1)*y j + d (j+1)*y (j+2)) :
    F τ a d 1 s - d s * a 1 * F τ a d 2 (s-2) =
      (∏ j ∈ range s, a (j+1)) + ∏ j ∈ range s, d (j+1) := by
  obtain ⟨m,rfl⟩ : ∃ m, s = m+2 := ⟨s-2,by omega⟩
  have h := right_end τ a d y he (m+1)
  have k := left_end τ a d y he m
  have h0 : y (m+2) = y 0 := by simpa using hp 0
  have h1 : y (m+3) = y 1 := by rw [show m+3 = 1+(m+2) by omega,hp]
  rw [show m+1+1 = m+2 by omega, show m+1+2 = m+3 by omega,h0,h1] at h
  rw [h0] at k
  rw [Nat.add_sub_cancel, prod_range_succ (fun j => d (j+1))]
  apply mul_right_cancel₀ hy
  linear_combination h + d (m+2) * k

end XXZ.Step60.Cycle
