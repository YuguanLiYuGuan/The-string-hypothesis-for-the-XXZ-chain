import XXZ.Paper93BJWalkDef
import XXZ.PhaseThreeCountInverse

/-! Positivity in the triangular system.  Decompose a nearest-neighbour
path at each first passage to distance s from its last recorded multiple
of s. The signs of the completed passages are summed separately by W. -/

open Finset
namespace XXZ.Paper93B.Walk
variable {s t i j n : ℕ}

/-- V(s,t,i,j) counts shapes with j completed passages, one sign fixed
for each passage, and residual displacement i ≥ 0. At a return to zero
either adjacent site is possible. A completed passage has fixed sign. -/
def V (s : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, i, j => if i = 0 ∧ j = 0 then 1 else 0
  | t+1, 0, j => 2 * V s t 1 j + (if j = 0 then 0 else V s t (s-1) (j-1))
  | t+1, i+1, j => if i+1 < s then V s t i j + V s t (i+2) j else 0

theorem V_out (hs : 2 ≤ s) (t j : ℕ) : V s t s j = 0 := by
  cases s with
  | zero => omega
  | succ s =>
    cases t <;> simp [V]

theorem V_support (hs : 2 ≤ s) (h : t < j*s+i) : V s t i j = 0 := by
  induction t generalizing i j with
  | zero =>
    rw [V,ite_eq_right]
    rintro ⟨rfl,rfl⟩
    simp at h
  | succ t ih =>
    cases i with
    | zero =>
      rw [V,ih (i:=1) (j:=j) (by omega),mul_zero,zero_add]
      cases j with
      | zero => simp
      | succ j =>
        rw [Nat.succ_mul] at h
        rw [ite_eq_right (by omega),Nat.succ_sub_one]
        exact ih (by omega)
    | succ i =>
      rw [V,ih (i:=i) (j:=j) (by omega),ih (i:=i+2) (j:=j) (by omega)]
      simp

theorem advance (h : 0 < V s t 0 j) (hi : i < s) : 0 < V s (t+i) i j := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [← Nat.add_assoc,V,ite_eq_left hi]
    exact Nat.add_pos_left (ih (by omega)) _

theorem passages (hs : 2 ≤ s) (j : ℕ) : 0 < V s (j*s) 0 j := by
  induction j with
  | zero => simp [V]
  | succ j ih =>
    have hh := advance (i:=s-1) ih (by omega)
    rw [show (j+1)*s = j*s+(s-1)+1 by rw [Nat.succ_mul];omega,V,
      ite_eq_right (by omega),Nat.succ_sub_one]
    exact Nat.add_pos_right _ hh

theorem extra_steps (hs : 2 ≤ s) (h : 0 < V s t 0 j) (n : ℕ) :
    0 < V s (t+2*n) 0 j := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hi := advance (i:=1) ih (by omega)
    rw [show t+2*(n+1) = t+2*n+1+1 by omega,V]
    exact Nat.add_pos_left (Nat.mul_pos (by decide) hi) _

theorem full_pos (hs : 2 ≤ s) (h : j*s ≤ n) : 0 < V s (2*n) 0 (2*j) := by
  have he := extra_steps hs (passages hs (2*j)) (n-j*s)
  rwa [show 2*j*s+2*(n-j*s)=2*n by rw [mul_assoc];omega] at he

end XXZ.Paper93B.Walk
