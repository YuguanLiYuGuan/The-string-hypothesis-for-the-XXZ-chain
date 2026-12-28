import AnnalsGibbs.ClaudeTBAGapB5
import Mathlib.Data.Matrix.Mul

/-!
The iteration for the majorant on one run (08_easyplane.tex:134-144).  The rows r, …, r+ℓ-1 belong to one run and H_{r-1} is
prescribed.  With m in place of q and 𝒟_{c,d} as the last diagonal operator for d > 0 (zero for d = 0) the matrix of the norm
bounds of the rows has row sums at most one, below one in the first row, and positive entries below the diagonal.  Hence all row
sums of its ℓ-th power are below one.  The Neumann series is bounded by (i+1)(2ℓ-i) in the row r+i.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α : ℝ} {N : ℕ∞} {ℓ : ℕ}

/-! ### Powers of a nonnegative matrix -/

theorem row_pow_succ (R : Matrix (Fin ℓ) (Fin ℓ) ℝ) (n : ℕ) (i : Fin ℓ) :
    ∑ j, (R ^ (n+1)) i j = ∑ k, R i k * ∑ j, (R ^ n) k j := by
  simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem row_pow_zero (R : Matrix (Fin ℓ) (Fin ℓ) ℝ) (i : Fin ℓ) : ∑ j, (R ^ 0) i j = 1 := by
  rw [pow_zero]; simp [Matrix.one_apply]

theorem row_pow_nonneg {R : Matrix (Fin ℓ) (Fin ℓ) ℝ} (h0 : ∀ i j, 0 ≤ R i j) (n : ℕ) (i : Fin ℓ) :
    0 ≤ ∑ j, (R ^ n) i j := by
  induction n generalizing i with
  | zero => rw [row_pow_zero]; exact zero_le_one
  | succ n ih => rw [row_pow_succ]; exact Finset.sum_nonneg fun k _ => mul_nonneg (h0 _ _) (ih k)

/-- **Some power has maximal row sum below one** (08_easyplane.tex:142-144): if the row sums of a nonnegative ℓ × ℓ matrix are at
most one, the first one is below one, and every other row has a positive entry left of the diagonal, then all row sums of the
ℓ-th power are below one. -/
theorem row_pow_lt {R : Matrix (Fin ℓ) (Fin ℓ) ℝ} (h0 : ∀ i j, 0 ≤ R i j) (h1 : ∀ i, ∑ j, R i j ≤ 1)
    (hl : ∀ i : Fin ℓ, (i:ℕ) = 0 → ∑ j, R i j < 1) (hr : ∀ i j : Fin ℓ, (j:ℕ) + 1 = i → 0 < R i j) (i : Fin ℓ) :
    ∑ j, (R ^ ℓ) i j < 1 := by
  have key : ∀ n : ℕ, (∀ i, ∑ j, (R ^ n) i j ≤ 1) ∧ ∀ i : Fin ℓ, (i:ℕ) < n → ∑ j, (R ^ n) i j < 1 := by
    intro n
    induction n with
    | zero => exact ⟨fun i => (row_pow_zero R i).le, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨b, c⟩ := ih
      have le : ∀ i k, R i k * ∑ j, (R ^ n) k j ≤ R i k := fun i k => mul_le_of_le_one_right (h0 i k) (b k)
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · rw [row_pow_succ]; exact (Finset.sum_le_sum fun k _ => le i k).trans (h1 i)
      · rw [row_pow_succ]
        rcases Nat.eq_zero_or_pos (i:ℕ) with h2 | h2
        · exact (Finset.sum_le_sum fun k _ => le i k).trans_lt (hl i h2)
        · obtain ⟨j, hj⟩ : ∃ j : Fin ℓ, (j:ℕ) + 1 = i := ⟨⟨i - 1, by omega⟩, by change (i:ℕ) - 1 + 1 = i; omega⟩
          refine (Finset.sum_lt_sum (fun k _ => le i k) ⟨j, Finset.mem_univ _, ?_⟩).trans_le (h1 i)
          exact mul_lt_of_lt_one_right (hr i j hj) (c j (by omega))
  exact (key ℓ).2 i i.isLt

/-- If w ≥ 0 and 1 + R w ≤ w, then the partial sums of the Neumann series applied to one are at most w. -/
theorem neumann_le {R : Matrix (Fin ℓ) (Fin ℓ) ℝ} (h0 : ∀ i j, 0 ≤ R i j) {w : Fin ℓ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, 1 + ∑ k, R i k * w k ≤ w i) (n : ℕ) (i : Fin ℓ) :
    ∑ m ∈ Finset.range n, ∑ j, (R ^ m) i j ≤ w i := by
  induction n generalizing i with
  | zero => rw [Finset.sum_range_zero]; exact hw i
  | succ n ih =>
    rw [Finset.sum_range_succ', row_pow_zero, add_comm]
    refine le_trans (add_le_add le_rfl ?_) (h i)
    simp only [row_pow_succ]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ih k) (h0 i k)

/-! ### The matrix of a run -/

/-- The bound of the row r+i by the row r+k of the same run: m_j ∫s_c for the two neighbours and m_j ∫𝒟_{c,d} on the diagonal at
an interchange. -/
def runK (α : ℝ) (r i k : ℕ) : ℝ := mr α (r+i) * ((if k + 1 = i then ∫ x, sP (row α (r+i)).c x else 0) +
  (if i + 1 = k then ∫ x, sP (row α (r+i+1)).c x else 0) +
  if i = k then (if (row α (r+i)).sw then ∫ x, dP (row α (r+i)).c (row α (r+i)).d x else 0) else 0)

/-- The matrix of the norm bounds of the rows r, …, r+ℓ-1. -/
def runR (α : ℝ) (r ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ := fun i k => runK α r i k

section Run
variable {r : ℕ} (hL : IsLen α N) (hr1 : 1 ≤ r) (h2 : ((r + ℓ - 1 : ℕ):ℕ∞) ≤ N)
  (hr : ∀ i, r ≤ i → i + 1 < r + ℓ → ¬ (row α i).sw)
include hL hr1 h2 hr

/-- The action of the matrix on a vector: a row with a right neighbour in the run, and the last row. -/
theorem runR_apply (w : ℕ → ℝ) (i : Fin ℓ) : ∑ k : Fin ℓ, runR α r ℓ i k * w k =
    mr α (r+i) * ((if 1 ≤ (i:ℕ) then 1/2 * w (i-1) else 0) + (if (i:ℕ) + 1 < ℓ then 1/2 * w (i+1) else 0) +
      if (row α (r+i)).sw then 1/2 * w i else 0) := by
  have hi := i.isLt
  have hle : ∀ j, j < r + ℓ → (j:ℕ∞) ≤ N := fun j hj => le_trans (by exact_mod_cast (by omega : j ≤ r + ℓ - 1)) h2
  have hc : ∀ j, r ≤ j → j < r + ℓ → 0 < (row α j).c := fun j a b => hL.c_pos (hr1.trans a) (hle j b)
  have e0 : ∑ k : Fin ℓ, runR α r ℓ i k * w k = ∑ k ∈ Finset.range ℓ, runK α r i k * w k :=
    Fin.sum_univ_eq_sum_range (fun k => runK α r i k * w k) ℓ
  have s1 : ∑ k ∈ Finset.range ℓ, (if k + 1 = (i:ℕ) then ∫ x, sP (row α (r+i)).c x else 0) * w k =
      if 1 ≤ (i:ℕ) then 1/2 * w (i-1) else 0 := by
    split_ifs with h3
    · rw [Finset.sum_eq_single ((i:ℕ)-1), ite_eq_left (by omega), integral_sP (hc _ (by omega) (by omega))]
      · intro k _ hk; rw [ite_eq_right (by omega), zero_mul]
      · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk
    · exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by omega), zero_mul]
  have s2 : ∑ k ∈ Finset.range ℓ, (if (i:ℕ) + 1 = k then ∫ x, sP (row α (r+i+1)).c x else 0) * w k =
      if (i:ℕ) + 1 < ℓ then 1/2 * w (i+1) else 0 := by
    split_ifs with h3
    · rw [Finset.sum_eq_single ((i:ℕ)+1), ite_eq_left rfl, integral_sP (hc _ (by omega) (by omega))]
      · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
      · intro hk; exact absurd (Finset.mem_range.2 h3) hk
    · exact Finset.sum_eq_zero fun k hk => by
        have := Finset.mem_range.1 hk
        rw [ite_eq_right (by omega), zero_mul]
  have s3 : ∑ k ∈ Finset.range ℓ, (if (i:ℕ) = k then (if (row α (r+i)).sw then
      ∫ x, dP (row α (r+i)).c (row α (r+i)).d x else 0) else 0) * w k = if (row α (r+i)).sw then 1/2 * w i else 0 := by
    rw [Finset.sum_eq_single (i:ℕ), ite_eq_left rfl]
    · split_ifs with h3
      · rw [integral_dP (hc _ (by omega) (by omega)) h3.1]
      · rw [zero_mul]
    · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
    · intro hk; exact absurd (Finset.mem_range.2 hi) hk
  rw [e0, ← s1, ← s2, ← s3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by unfold runK; ring

/-- In a row with a right neighbour in the run m = 1 and the diagonal term is absent; in the last row m = 1 at an interchange. -/
theorem runR_rows (i : Fin ℓ) : ((i:ℕ) + 1 < ℓ → mr α (r+i) = 1 ∧ ¬ (row α (r+i)).sw) ∧
    ((row α (r+i)).sw → mr α (r+i) = 1) := by
  have hi := i.isLt
  refine ⟨fun h3 => ⟨?_, hr _ (by omega) (by omega)⟩, fun h3 => ite_eq_right h3.1.ne'⟩
  have h4 : ((r+i:ℕ):ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast (by omega : r + (i:ℕ) < r + ℓ - 1)) h2
  exact ite_eq_right (hL.d_pos _ (by omega) h4).ne'

theorem runR_nonneg (i k : Fin ℓ) : 0 ≤ runR α r ℓ i k := by
  unfold runR runK
  have hle : ∀ j, j < r + ℓ → (j:ℕ∞) ≤ N := fun j hj => le_trans (by exact_mod_cast (by omega : j ≤ r + ℓ - 1)) h2
  have hi := i.isLt
  have hc := hL.c_pos (show 1 ≤ r + (i:ℕ) by omega) (hle _ (by omega))
  refine mul_nonneg (by unfold mr; split_ifs <;> norm_num) (add_nonneg (add_nonneg ?_ ?_) ?_)
  · split_ifs
    · exact integral_nonneg fun x => (sP_pos hc x).le
    · exact le_rfl
  · split_ifs with h3
    · have := k.isLt
      exact integral_nonneg fun x => (sP_pos (hL.c_pos (by omega) (hle _ (by omega))) x).le
    · exact le_rfl
  · split_ifs with h3 h4
    · exact integral_nonneg fun x => (dP_pos hc h4.1 x).le
    · exact le_rfl
    · exact le_rfl

/-- **The matrix of the row norm bounds of a run** (08_easyplane.tex:142-144): its row sums are at most one, the first one is at
most one half, every other row has an entry at least one half left of the diagonal, and all row sums of its ℓ-th power are below
one. -/
theorem run_matrix : (∀ i, ∑ k, runR α r ℓ i k ≤ 1) ∧ (∀ i : Fin ℓ, (i:ℕ) = 0 → ∑ k, runR α r ℓ i k ≤ 1/2) ∧
    (∀ i j : Fin ℓ, (j:ℕ) + 1 = i → 1/2 ≤ runR α r ℓ i j) ∧ ∀ i, ∑ k, (runR α r ℓ ^ ℓ) i k < 1 := by
  have hm : ∀ j, mr α j = 1 ∨ mr α j = 2 := fun j => by unfold mr; split_ifs <;> simp
  have e : ∀ i : Fin ℓ, ∑ k, runR α r ℓ i k = mr α (r+i) * ((if 1 ≤ (i:ℕ) then 1/2 else 0) +
      (if (i:ℕ) + 1 < ℓ then 1/2 else 0) + if (row α (r+i)).sw then 1/2 else 0) := fun i => by
    have h3 := runR_apply hL hr1 h2 hr (fun _ => 1) i
    simp only [mul_one] at h3
    exact h3
  have a1 : ∀ i, ∑ k, runR α r ℓ i k ≤ 1 := fun i => by
    obtain ⟨b1, b2⟩ := runR_rows hL hr1 h2 hr i
    rw [e]
    by_cases h3 : (i:ℕ) + 1 < ℓ
    · rw [(b1 h3).1, ite_eq_right (b1 h3).2, ite_eq_left h3]; split_ifs <;> norm_num
    · rw [ite_eq_right h3]
      by_cases h4 : (row α (r+i)).sw
      · rw [b2 h4, ite_eq_left h4]; split_ifs <;> norm_num
      · rw [ite_eq_right h4]; rcases hm (r+i) with h5 | h5 <;> rw [h5] <;> split_ifs <;> norm_num
  have a2 : ∀ i : Fin ℓ, (i:ℕ) = 0 → ∑ k, runR α r ℓ i k ≤ 1/2 := fun i h0 => by
    obtain ⟨b1, b2⟩ := runR_rows hL hr1 h2 hr i
    rw [e, ite_eq_right (show ¬ 1 ≤ (i:ℕ) by omega)]
    by_cases h3 : (i:ℕ) + 1 < ℓ
    · rw [(b1 h3).1, ite_eq_right (b1 h3).2, ite_eq_left h3]; norm_num
    · rw [ite_eq_right h3]
      by_cases h4 : (row α (r+i)).sw
      · rw [b2 h4, ite_eq_left h4]; norm_num
      · rw [ite_eq_right h4]; norm_num
  have a3 : ∀ i j : Fin ℓ, (j:ℕ) + 1 = i → 1/2 ≤ runR α r ℓ i j := fun i j hj => by
    have hi := i.isLt
    have hc := hL.c_pos (show 1 ≤ r + (i:ℕ) by omega)
      (le_trans (by exact_mod_cast (by omega : r + (i:ℕ) ≤ r + ℓ - 1)) h2)
    unfold runR runK
    rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_right (by omega), integral_sP hc]
    rcases hm (r+i) with h5 | h5 <;> rw [h5] <;> norm_num
  refine ⟨a1, a2, a3, row_pow_lt (runR_nonneg hL hr1 h2 hr) a1 (fun i h0 => (a2 i h0).trans_lt (by norm_num))
    fun i j hj => lt_of_lt_of_le (by norm_num) (a3 i j hj)⟩

/-- **Convergence of the positive iteration** (08_easyplane.tex:142): the sum over all n of the row sums of the n-th power is at
most (i+1)(2ℓ-i) in the row r+i. -/
theorem run_neumann (i : Fin ℓ) : Summable (fun n => ∑ k, (runR α r ℓ ^ n) i k) ∧
    ∑' n, ∑ k, (runR α r ℓ ^ n) i k ≤ (i + 1) * (2 * ℓ - i) := by
  have h0 := runR_nonneg hL hr1 h2 hr
  have hw : ∀ i : Fin ℓ, (0:ℝ) ≤ (i + 1) * (2 * ℓ - i) := fun i => by
    have : ((i:ℕ):ℝ) ≤ ℓ := by exact_mod_cast i.isLt.le
    have h3 : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    exact mul_nonneg (by linarith) (by linarith)
  have hs : ∀ i : Fin ℓ, 1 + ∑ k : Fin ℓ, runR α r ℓ i k * (((k:ℕ):ℝ) + 1) * (2 * ℓ - (k:ℕ)) ≤ ((i:ℕ) + 1) * (2 * ℓ - (i:ℕ)) := by
    intro i
    obtain ⟨b1, b2⟩ := runR_rows hL hr1 h2 hr i
    have e := runR_apply hL hr1 h2 hr (fun k => ((k:ℝ) + 1) * (2 * ℓ - k)) i
    simp only [← mul_assoc] at e
    rw [e]
    have hi := i.isLt
    have hi' : ((i:ℕ):ℝ) + 1 ≤ ℓ := by exact_mod_cast hi
    have hi0 : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    have hl : (if 1 ≤ (i:ℕ) then 1/2 * (((((i:ℕ)-1:ℕ):ℝ) + 1)) * (2 * ℓ - ((i:ℕ)-1:ℕ)) else 0) =
        1/2 * (i:ℕ) * (2 * ℓ - (i:ℕ) + 1) := by
      split_ifs with h3
      · rw [Nat.cast_sub h3]; push_cast; ring
      · have : (i:ℕ) = 0 := by omega
        rw [this]; push_cast; ring
    rw [hl]
    by_cases h3 : (i:ℕ) + 1 < ℓ
    · rw [(b1 h3).1, ite_eq_right (b1 h3).2, ite_eq_left h3]; push_cast; nlinarith
    · have h6 : (ℓ:ℝ) = (i:ℕ) + 1 := by exact_mod_cast (by omega : ℓ = (i:ℕ) + 1)
      rw [ite_eq_right h3]
      by_cases h4 : (row α (r+i)).sw
      · rw [b2 h4, ite_eq_left h4, h6]; nlinarith
      · rw [ite_eq_right h4, h6]
        have : mr α (r+i) ≤ 2 := by unfold mr; split_ifs <;> norm_num
        nlinarith [mul_nonneg hi0 (by linarith : (0:ℝ) ≤ (i:ℕ) + 3)]
  have hb := fun n => neumann_le h0 hw (fun i => by simpa only [mul_assoc] using hs i) n i
  have hn : ∀ n, 0 ≤ ∑ k, (runR α r ℓ ^ n) i k := fun n => row_pow_nonneg h0 n i
  exact ⟨summable_of_sum_range_le hn hb, Real.tsum_le_of_sum_range_le hn hb⟩

end Run

#print axioms row_pow_lt
#print axioms run_matrix
#print axioms run_neumann
end XXZ.AnnalsGibbs.TBA.Plane
end
