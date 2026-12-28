import XXZ.Paper93BJWalkDef
import Mathlib.Data.Nat.Choose.Basic

/-!
# Endpoint counts for nearest-neighbour paths on the integer line

If p steps go to the left, the endpoint is t - 2p. The two possibilities
for the last step give Pascal's identity. We use Nat.choose_succ_succ from
leanprover-community/mathlib4 (Apache-2.0, revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
-/

namespace XXZ.Paper93B.Walk

private theorem above (t : ℕ) (z : ℤ) (h : (t : ℤ) < z) : W t z = 0 := by
  induction t generalizing z with
  | zero => rw [W, ite_eq_right (by omega)]
  | succ t ih => rw [W, ih (z - 1) (by omega), ih (z + 1) (by omega)]

private theorem opposite_parity (t : ℕ) (z : ℤ) (h : ((t : ℤ) - z) % 2 ≠ 0) :
    W t z = 0 := by
  induction t generalizing z with
  | zero => rw [W, ite_eq_right (by omega)]
  | succ t ih => rw [W, ih (z - 1) (by omega), ih (z + 1) (by omega)]

/-- The formula includes p > t, in which case both sides vanish. -/
theorem choose_endpoint (t p : ℕ) (z : ℤ) (he : z = (t : ℤ) - 2 * p) :
    W t z = t.choose p := by
  induction t generalizing z p with
  | zero =>
    cases p with
    | zero => rw [W, ite_eq_left (by omega), Nat.choose_zero_right]
    | succ p => rw [W, ite_eq_right (by omega), Nat.choose_zero_succ]
  | succ t ih =>
    cases p with
    | zero =>
      rw [W, ih 0 (z - 1) (by omega), above t (z + 1) (by omega), Nat.add_zero,
        Nat.choose_zero_right, Nat.choose_zero_right]
    | succ p =>
      rw [W, ih (p + 1) (z - 1) (by omega), ih p (z + 1) (by omega),
        Nat.choose_succ_succ, Nat.add_comm]

theorem even (n r : ℕ) :
    W (2*n) (2*(r : ℤ)) = if r ≤ n then (2*n).choose (n-r) else 0 := by
  split
  · exact choose_endpoint _ _ _ (by omega)
  · exact above _ _ (by omega)

theorem odd (n r : ℕ) : W (2*n+1) (2*(r : ℤ)) = 0 :=
  opposite_parity _ _ (by omega)

end XXZ.Paper93B.Walk
