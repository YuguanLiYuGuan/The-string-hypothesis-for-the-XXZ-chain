import Mathlib
import XXZ.Step34WallsCount

/-! Open-chain histogram. The two choices of the leftmost spin give the
factor 2. Symmetry around n follows by complementing both binomial indices. -/
noncomputable section
open Finset
namespace XXZ.Step33.WallCount

variable {N : ℕ}

def bits (N : ℕ) : Finset (Fin N) ≃ Bits N where
  toFun s i := decide (i ∈ s)
  invFun w := univ.filter (fun i => w i = true)
  left_inv s := by ext i; simp
  right_inv w := by funext i; simp

lemma num_bits (s : Finset (Fin N)) : num true (bits N s) = s.card := by
  simp [num,bits]

def changes (w : Bits (N+1)) : ℕ :=
  ∑ i : Fin N, if w i.castSucc = w i.succ then 0 else 1

lemma changes_start (b : Bool) (w : Bits N) : changes (start b w) = path b w := by
  simp [changes,path]

lemma changes_bits {m : ℕ} (s : Sector (N+1) m) :
    domainWallCount s = changes (bits (N+1) s.val) := by
  change (∑ i : Fin N, if i.castSucc ∈ s.val ↔ i.succ ∈ s.val then 0 else 1) = _
  simp [changes,bits]

lemma sector_hist (N m k : ℕ) :
    (∑ s : Sector (N+1) m, if domainWallCount s = k then (1:ℕ) else 0) =
    ∑ w : Bits (N+1), if num true w = m ∧ changes w = k then (1:ℕ) else 0 := by
  let f (s : Finset (Fin (N+1))) := if changes (bits (N+1) s) = k then (1:ℕ) else 0
  rw [← Equiv.sum_comp (bits (N+1))]
  simp_rw [changes_bits, num_bits]
  rw [← sum_subtype (p := fun s : Finset (Fin (N+1)) => s.card = m)
    (univ.filter (fun s => s.card = m)) (by simp) f, sum_filter]
  simp [f, ite_and]

def hist (n k : ℕ) : ℕ :=
  ∑ s : Word n, if domainWallCount s = k then (1:ℕ) else 0

lemma half_start (n k : ℕ) (b : Bool) :
    (∑ w : Bits (2*n+1), if num true (start b w) = n+1 ∧ changes (start b w) = k
       then (1:ℕ) else 0) = coef n (n+1) k := by
  rw [← count_eq (2*n+1) b n (n+1) k (by omega)]
  unfold count
  apply sum_congr rfl
  intro w _
  have h := num_add true w
  cases b <;> simp [changes_start,num_start] at h ⊢ <;> split_ifs <;> omega

lemma hist_eq (n k : ℕ) : hist (n+1) k = 2 * coef n (n+1) k := by
  unfold hist Word
  rw [show 2*(n+1) = (2*n+1)+1 by omega, sector_hist, sum_start true,
    half_start, half_start, two_mul]

theorem hist_zero (n : ℕ) : hist (n+1) 0 = 0 := by simp [hist_eq,coef]

theorem hist_succ (n k : ℕ) : hist (n+1) (k+1) =
    2 * n.choose ((k+1)/2) * n.choose (k/2) := by
  rw [hist_eq, coef, mul_assoc]

theorem hist_symm (n k : ℕ) (hk : k ≤ 2*(n+1)) :
    hist (n+1) k = hist (n+1) (2*(n+1)-k) := by
  have top : hist (n+1) (2*(n+1)) = 0 := by
    rw [show 2*(n+1) = (2*n+1)+1 by omega, hist_succ,
      Nat.choose_eq_zero_of_lt (show n < (2*n+1+1)/2 by omega)]
    simp
  by_cases he : k = 2*(n+1)
  · rw [he, Nat.sub_self, top, hist_zero]
  cases k with
  | zero => simp [hist_zero,top]
  | succ k =>
    have hi : n.choose ((k+1)/2) = n.choose ((2*n-k)/2) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hj : n.choose (k/2) = n.choose ((2*n-k+1)/2) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [show 2*(n+1)-(k+1) = (2*n-k)+1 by omega, hist_succ, hist_succ, hi, hj]
    ring

end XXZ.Step33.WallCount
