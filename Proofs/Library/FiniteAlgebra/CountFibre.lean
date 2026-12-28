import XXZ.PhaseThreeCount
import Mathlib.Data.Fintype.BigOperators

/-! Step 61 §5. The generic fibre, its decomposition into local branches
and the auxiliary fibre over each solution are assumptions. Their sizes
give all rows of (2) by counting the same finite set in two ways. -/

open Finset
namespace XXZ.PhaseThreeCount

variable {n s : ℕ}

/-- The solution labels of (1) are independent of r. Each solution has
its own auxiliary equation (10). The index k+r instead of k-r in (11)
makes the auxiliary fibre empty if k < r. -/
structure Fibres (n s : ℕ) where
  solution : ℕ → Type
  branch : ℕ → Type
  aux : ℕ → (k : ℕ) → solution k → Type
  [solFin : ∀ k, Fintype (solution k)]
  [branchFin : ∀ r, Fintype (branch r)]
  [auxFin : ∀ r k a, Fintype (aux r k a)]
  index : ∀ r, r ≤ n / s →
    (Σ k : Fin (n / s + 1), Σ a : solution k.val, aux r k.val a) ≃ branch r
  degree : ∀ r ≤ n / s, Fintype.card (branch r) = (2*n).choose (n-r*s)
  localDegree : ∀ r ≤ n / s, ∀ k ≤ n / s, ∀ a : solution k,
    Fintype.card (aux r k a) = (2*k).choose (k+r)

attribute [instance] Fibres.solFin Fibres.branchFin Fibres.auxFin

namespace Fibres

variable (D : Fibres n s)

def count (k : ℕ) := Fintype.card (D.solution k)

/-- Equation (2) from the generic fibre degree, (11) and the
exhaustive indexing of the branches at the limiting parameter. -/
theorem rows : Rows n s D.count := by
  intro r hr
  rw [extend_row, ← D.degree r hr, ← Fintype.card_congr (D.index r hr),
    Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.card_sigma]
  simp only [D.localDegree r hr k.val (Nat.le_of_lt_succ k.isLt), sum_const,
    card_univ, nsmul_eq_mul, Nat.cast_id, count, mul_comm]

/-- The k value of a half-filled branch. -/
def level (b : D.branch 0) : ℕ :=
  ((D.index 0 (Nat.zero_le _)).symm b).1.val

/-- Sum any function of k over the half-filled branches, keeping the
central binomial multiplicity for each solution of (1). -/
theorem sum_level (w : ℕ → ℤ) :
    ∑ b : D.branch 0, w (D.level b) =
      ∑ k ∈ range (n / s + 1), (D.count k : ℤ) * ((2*k).choose k : ℤ) * w k := by
  rw [← Equiv.sum_comp (D.index 0 (Nat.zero_le _)) (fun b => w (D.level b)),
    Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma]
  simp only [level, Equiv.symm_apply_apply, sum_const, card_univ, nsmul_eq_mul,
    D.localDegree 0 (Nat.zero_le _) k.val (Nat.le_of_lt_succ k.isLt), Nat.add_zero,
    count, mul_assoc]

theorem sum_order :
    ∑ b : D.branch 0, -((s : ℤ)-2) * D.level b =
      -2 * ((s : ℤ)-2) * ∑ r ∈ range (n / s + 1),
        (r : ℤ) * ((2*n).choose (n-r*s) : ℤ) := by
  rw [D.sum_level (fun k => -((s : ℤ)-2)*k)]
  exact D.rows.order

end Fibres
end XXZ.PhaseThreeCount
