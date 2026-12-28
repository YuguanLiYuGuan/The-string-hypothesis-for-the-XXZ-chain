import XXZ.Step37WallMoments
import XXZ.Step37Walls
import XXZ.Step37Flip

/-! Step 61, eq. (4) in step61_lead.md.
Pair a word with its spin flip. Their wall counts are equal, while the
endpoint correction in `walls_eq` changes sign. This recovers the second
moment of the wall count from the two ascent moments of step 37. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37

variable {n : ℕ}

private lemma walls_compl (s : Word n) : domainWallCount (flipWord s) = domainWallCount s := by
  change (∑ j : Fin (2*n-1),
    if (left j ∈ (flipWord s).val ↔ right j ∈ (flipWord s).val) then 0 else 1) =
    ∑ j : Fin (2*n-1), if (left j ∈ s.val ↔ right j ∈ s.val) then 0 else (1:ℕ)
  simp only [flp_mem_flipWord, not_iff_not]

private lemma walls_ends (s : Word n) (z l : Fin (2*n)) (hz : z.val = 0)
    (hl : l.val + 1 = 2*n) :
    (domainWallCount s : ℤ) = 2 * ((ascents s).card : ℤ) +
      (if z ∈ s.val then 1 else 0) - (if l ∈ s.val then 1 else 0) := by
  have hs : startOcc s ↔ z ∈ s.val := by
    constructor
    · rintro ⟨a, ha, h0⟩
      exact (show a = z from Fin.ext (h0.trans hz.symm)) ▸ ha
    · exact fun h => ⟨z, h, hz⟩
  have he : endOcc s ↔ l ∈ s.val := by
    constructor
    · rintro ⟨a, ha, h0⟩
      exact (show a = l from Fin.ext (by omega)) ▸ ha
    · exact fun h => ⟨l, h, hl⟩
  simpa only [hs, he] using walls_eq s

private lemma walls_pair (s : Word n) (z l : Fin (2*n)) (hz : z.val = 0)
    (hl : l.val + 1 = 2*n) :
    (2 * ((ascents s).card : ℤ) - n)^2 + (2 * ((ascents (flipWord s)).card : ℤ) - n)^2 =
      2 * (((domainWallCount s : ℤ) - n)^2 + (if z ∈ s.val ∧ l ∉ s.val then 1 else 0)
        + (if l ∈ s.val ∧ z ∉ s.val then 1 else 0)) := by
  have h := walls_ends s z l hz hl
  have g := walls_ends (flipWord s) z l hz hl
  simp only [walls_compl, flp_mem_flipWord] at g
  have h1 : 2 * ((ascents s).card : ℤ) = domainWallCount s -
      (if z ∈ s.val then 1 else 0) + (if l ∈ s.val then 1 else 0) := by omega
  have h2 : 2 * ((ascents (flipWord s)).card : ℤ) = domainWallCount s -
      (if z ∉ s.val then 1 else 0) + (if l ∉ s.val then 1 else 0) := by omega
  rw [h1, h2]
  by_cases a : z ∈ s.val <;> by_cases b : l ∈ s.val <;> simp [a, b] <;> ring

private theorem walls_sq_sub (hn : 2 ≤ n) :
    ∑ s : Word n, ((domainWallCount s : ℤ) - n)^2 =
      ∑ s : Word n, (2 * ((ascents s).card : ℤ) - n)^2 -
        2 * (Nat.centralBinom (n-1) : ℤ) := by
  let z : Fin (2*n) := ⟨0, by omega⟩
  let l : Fin (2*n) := ⟨2*n-1, by omega⟩
  have hl : l.val + 1 = 2*n := by dsimp [l]; omega
  have hzl : z ≠ l := Fin.ne_of_val_ne (by dsimp [z, l]; omega)
  have h := sum_congr (s₁ := univ) rfl (fun s _ => walls_pair s z l rfl hl)
  let e : Equiv.Perm (Word n) := ⟨flipWord, flipWord, flipWord_flipWord, flipWord_flipWord⟩
  have he : (∑ s : Word n, (2 * ((ascents (flipWord s)).card : ℤ) - n)^2) =
      ∑ s : Word n, (2 * ((ascents s).card : ℤ) - n)^2 :=
    Equiv.sum_comp e (fun s => (2 * ((ascents s).card : ℤ) - n)^2)
  simp only [← mul_sum, sum_add_distrib] at h
  rw [he, wm_pat1 (by omega) _ _ hzl, wm_pat1 (by omega) _ _ hzl.symm] at h
  linarith only [h]

theorem walls_second_moment (hn : 2 ≤ n) :
    (2 * (n : ℝ) - 1) * ∑ s : Word n, ((domainWallCount s : ℝ) - n)^2 =
      (n : ℝ) * (n - 1 : ℝ) * dimR n := by
  unfold dimR
  suffices (2 * (n : ℤ) - 1) * ∑ s : Word n, ((domainWallCount s : ℤ) - n)^2 =
      (n : ℤ) * (n - 1 : ℤ) * ((2*n).choose n : ℤ) by exact_mod_cast this
  have ex (s : Word n) : (2 * ((ascents s).card : ℤ) - n)^2 =
      4 * ((ascents s).card : ℤ)^2 - (4 * (n:ℤ)) * (ascents s).card + (n:ℤ)^2 := by ring
  rw [walls_sq_sub hn]
  simp only [ex, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [wm_sum_card_sq hn, wm_sum_card (by omega), sum_const, card_univ, nsmul_eq_mul,
    XXZ.sector_card, ← Nat.centralBinom_eq_two_mul_choose]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m+2-1 = m+1 by omega, show m+2-2 = m by omega,
    show 2*(m+2)-1-1 = 2*m+2 by omega, show 2*(m+2)-1-2 = 2*m+1 by omega,
    show 2*(m+2)-1 = 2*m+3 by omega]
  have r1 : ((m:ℤ) + 1) * (Nat.centralBinom (m + 1) : ℤ)
      = 2 * (2 * (m:ℤ) + 1) * (Nat.centralBinom m : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have r2 : ((m:ℤ) + 2) * (Nat.centralBinom (m + 2) : ℤ)
      = 2 * (2 * ((m:ℤ) + 1) + 1) * (Nat.centralBinom (m + 1) : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (m+1)
  push_cast
  linear_combination (-4 * (2*(m:ℤ)+3) * ((m:ℤ)+1)) * r1 +
    (2 * ((m:ℤ)+2) * ((m:ℤ)+1) + 1) * r2

end XXZ.Step61.Fixed
