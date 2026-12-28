import AnnalsGibbs.ClaudeTBAJump
import AnnalsGibbs.ClaudeTBAGap

/-!
The algebra of the source terms (4.30) and of the elimination that turns the shift relations of
the reduced logarithms into the nearest neighbour equations (4.21), (4.22).
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- M'_j = σ_j S_{1-A_j}; the formal row 0 has A = 1, so M'_0 = 0. -/
def Ms (α x : ℝ) (j : ℕ) : ℝ := (row α j).σ * Sh (1 - (row α j).A) x

/-- N'_j = -σ_j S_{1-c_j}. -/
def Ns (α x : ℝ) (j : ℕ) : ℝ := -(row α j).σ * Sh (1 - (row α j).c) x

/-- j > k lies in the same run as k. -/
def SameRun (α : ℝ) (k j : ℕ) : Prop := k < j ∧ ∀ i, k ≤ i → i < j → ¬ (row α i).sw

/-- j is the first row of the run following that of k. -/
def NextRun (α : ℝ) (k j : ℕ) : Prop := k < j ∧ (row α (j-1)).sw ∧ ∀ i, k ≤ i → i < j - 1 → ¬ (row α i).sw

/-- r'_j of (4.30) for a pair of dimension D_k. -/
def rs (α x : ℝ) (k j : ℕ) : ℝ :=
  if j ≤ k then -2 * Ch (row α k).d x * Ms α x j
  else if SameRun α k j then -2 * Ch (row α j).d x * Ms α x k else 0

/-- The derivative of B_j: r'_j/m_j, plus N'_k at k and M'_k at the first row of the next run. -/
def bs (α x : ℝ) (k j : ℕ) : ℝ :=
  rs α x k j / mr α j + (if j = k then Ns α x k else 0) + if NextRun α k j then Ms α x k else 0

/-- a_j^{(k)} of (4.30). -/
def as (α x : ℝ) (k j : ℕ) : ℝ :=
  if j = k then -(row α k).σ / Ch (row α k).c x
  else if j < k ∧ (row α j).sw then
    -(row α j).σ * Ch (row α k).d x / (Ch (row α j).c x * Ch (row α j).d x) else 0

variable {α : ℝ} {N : ℕ∞}

/-- C_d S_{1-d} + C_c S_{1-c} - C_{c-d} S_{1-c-d} = 1. -/
theorem triple_one (c d x : ℝ) :
    Ch d x * Sh (1-d) x + Ch c x * Sh (1-c) x - Ch (c-d) x * Sh (1-c-d) x = 1 := by
  have h1 := Sh_add (1-d) d x
  have h2 := Sh_add (1-c) c x
  have h3 := Sh_add (1-c-d) (c-d) x
  rw [sub_add_cancel, Sh_one] at h1 h2
  rw [show 1 - c - d + (c - d) = 1 - d - d by ring, show 1 - c - d - (c - d) = 1 - c - c by ring] at h3
  linarith

/-- S_{1-α} - C_{1-2α} S_α = C_α S_{1-2α}. -/
theorem first_source (α x : ℝ) :
    Sh (1-α) x - Ch (1-2*α) x * Sh α x = Ch α x * Sh (1-2*α) x := by
  have h := Sh_addition (1-2*α) α x
  rw [show 1 - 2*α + α = 1 - α by ring] at h
  linarith

/-- A_{j-1} = A_j + c_j. -/
theorem A_prev (h0 : α ≤ 1/2) {j : ℕ} (h1 : 1 ≤ j) :
    (row α (j-1)).A = (row α j).A + (row α j).c := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, row_succ h0]
  by_cases hs : (row α n).d < (row α n).c
  · rw [Step.next_sw _ hs]; change _ = (row α n).c + (row α n).d; unfold Step.d; ring
  · rw [Step.next_not _ hs]; change _ = (row α n).d + (row α n).c; unfold Step.d; ring

/-- 2 C_c M'_j = ε_j M'_{j-1} + σ_j S_{1-d}. -/
theorem Ms_rec (h0 : α ≤ 1/2) (x : ℝ) {j : ℕ} (h1 : 1 ≤ j) :
    2 * Ch (row α j).c x * Ms α x j =
      (row α j).σ * (row α (j-1)).σ * Ms α x (j-1) + (row α j).σ * Sh (1 - (row α j).d) x := by
  have h := Sh_add (1 - (row α j).A) (row α j).c x
  have hσ := sg_sq α (j-1)
  have e1 : 1 - (row α j).A + (row α j).c = 1 - (row α j).d := by unfold Step.d; ring
  have e2 : 1 - (row α j).A - (row α j).c = 1 - (row α (j-1)).A := by rw [A_prev h0 h1]; ring
  rw [e1, e2] at h
  unfold Ms
  linear_combination (row α j).σ * h - ((row α j).σ * Sh (1 - (row α (j-1)).A) x) * hσ

/-- C_c N'_j - C_A M'_j + ε_j C_d M'_{j-1} = -σ_j. -/
theorem Ns_rec (h0 : α ≤ 1/2) (x : ℝ) {j : ℕ} (h1 : 1 ≤ j) :
    Ch (row α j).c x * Ns α x j - Ch (row α j).A x * Ms α x j +
      (row α j).σ * (row α (j-1)).σ * Ch (row α j).d x * Ms α x (j-1) = -(row α j).σ := by
  have h := triple_one (row α j).A (row α j).c x
  have hσ := sg_sq α (j-1)
  have e2 : 1 - (row α j).A - (row α j).c = 1 - (row α (j-1)).A := by rw [A_prev h0 h1]; ring
  rw [e2] at h
  change _ + _ - Ch (row α j).d x * _ = 1 at h
  unfold Ms Ns
  linear_combination (-(row α j).σ) * h +
    ((row α j).σ * Ch (row α j).d x * Sh (1 - (row α (j-1)).A) x) * hσ

/-- (I - 𝒦) M' = Σ δ_j σ_j/(2 C_c C_d) on ordinary rows. -/
theorem KF_Ms (hL : IsLen α N) (x : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < N) :
    Ms α x j - KF α N x (Ms α x) j =
      if (row α j).sw then (row α j).σ / (2 * Ch (row α j).c x * Ch (row α j).d x) else 0 := by
  have h0 := hL.le_half
  have hd := hL.d_pos j h1 h2
  have hr := Ms_rec h0 x h1
  have hc := (Ch_pos (row α j).c x).ne'
  have hD := (Ch_pos (row α j).d x).ne'
  have p1 : (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * (1 / (2 * Ch (row α j).c x) * Ms α x (j-1)) else 0) =
      (row α j).σ * (row α (j-1)).σ * (1 / (2 * Ch (row α j).c x) * Ms α x (j-1)) := by
    by_cases h3 : 2 ≤ j
    · rw [ite_eq_left h3]
    · obtain rfl : j = 1 := by omega
      rw [ite_eq_right h3]
      have : Ms α x (1-1) = 0 := by
        change 1 * Sh (1 - 1) x = 0; rw [sub_self]; unfold Sh; simp
      rw [this]; ring
  unfold KF
  rw [p1, ite_eq_left h2]
  have e : row α (j+1) = (row α j).next := row_succ h0 j
  by_cases hs : (row α j).d < (row α j).c
  · have hs' : (row α j).sw := ⟨hd, hs⟩
    rw [ite_eq_left hs', ite_eq_left hs', e, Step.next_sw _ hs]
    have e1 : Ms α x (j+1) = -(row α j).σ * Sh (1 - (row α j).c) x := by
      unfold Ms; rw [e, Step.next_sw _ hs]
    rw [e1]
    have h3 := triple_one (row α j).c (row α j).d x
    have e3 : 1 - (row α j).c - (row α j).d = 1 - (row α j).A := by unfold Step.d; ring
    rw [e3] at h3
    have e4 : Ms α x j = (row α j).σ * Sh (1 - (row α j).A) x := rfl
    simp only
    rw [e4] at hr ⊢
    generalize Ms α x (j-1) = m0 at *
    generalize Ch (row α j).c x = cc at *
    generalize Ch (row α j).d x = cd at *
    generalize Ch ((row α j).c - (row α j).d) x = ce at *
    generalize Sh (1 - (row α j).A) x = sA at *
    generalize Sh (1 - (row α j).c) x = sc at *
    generalize Sh (1 - (row α j).d) x = sd at *
    generalize (row α (j-1)).σ = τ at *
    generalize (row α j).σ = σ at *
    field_simp
    linear_combination cd * hr + σ * h3
  · have hs' : ¬ (row α j).sw := fun h3 => hs h3.2
    rw [ite_eq_right hs', ite_eq_right hs', e, Step.next_not _ hs]
    have e1 : Ms α x (j+1) = (row α j).σ * Sh (1 - (row α j).d) x := by
      unfold Ms; rw [e, Step.next_not _ hs]
    rw [e1]
    simp only
    generalize Ms α x (j-1) = m0 at *
    generalize Ms α x j = m1 at *
    generalize Ch (row α j).c x = cc at *
    generalize Sh (1 - (row α j).d) x = sd at *
    field_simp
    linear_combination hr

theorem rs_le {x : ℝ} {k j : ℕ} (h : j ≤ k) : rs α x k j = -2 * Ch (row α k).d x * Ms α x j := ite_eq_left h

theorem rs_same {x : ℝ} {k j : ℕ} (h : SameRun α k j) : rs α x k j = -2 * Ch (row α j).d x * Ms α x k := by
  unfold rs; rw [ite_eq_right (not_le.2 h.1), ite_eq_left h]

theorem rs_other {x : ℝ} {k j : ℕ} (h1 : k < j) (h : ¬ SameRun α k j) : rs α x k j = 0 := by
  unfold rs; rw [ite_eq_right (not_le.2 h1), ite_eq_right h]

theorem Ms_zero (α x : ℝ) : Ms α x 0 = 0 := by
  change 1 * Sh (1 - 1) x = 0; rw [sub_self]; unfold Sh; simp

/-- The symbol of 𝒦 on a sequence vanishing at 0. -/
theorem KF_first {x : ℝ} {φ : ℕ → ℝ} (h0 : φ 0 = 0) {j : ℕ} (h1 : 1 ≤ j) :
    KF α N x φ j = (row α j).σ * (row α (j-1)).σ * (1 / (2 * Ch (row α j).c x) * φ (j-1)) +
      (if (j:ℕ∞) < N then 1 / (2 * Ch (row α (j+1)).c x) * φ (j+1) else 0) +
      (if (row α j).sw then Ch ((row α j).c - (row α j).d) x /
        (2 * Ch (row α j).c x * Ch (row α j).d x) * φ j else 0) := by
  unfold KF
  by_cases h3 : 2 ≤ j
  · rw [ite_eq_left h3]
  · obtain rfl : j = 1 := by omega
    rw [ite_eq_right h3, show 1 - 1 = 0 from rfl, h0]; ring

/-- Data of the row after a row without interchange. -/
theorem next_run (h0 : α ≤ 1/2) {j : ℕ} (hs : ¬ (row α j).d < (row α j).c) :
    (row α (j+1)).c = (row α j).c ∧ (row α (j+1)).σ = (row α j).σ ∧
      (row α (j+1)).d = (row α j).d - (row α j).c := by
  rw [row_succ h0, Step.next_not _ hs]; exact ⟨rfl, rfl, rfl⟩

/-- Data of the row after an interchange. -/
theorem next_swap (h0 : α ≤ 1/2) {j : ℕ} (hs : (row α j).d < (row α j).c) :
    (row α (j+1)).c = (row α j).d ∧ (row α (j+1)).σ = -(row α j).σ := by
  rw [row_succ h0, Step.next_sw _ hs]; exact ⟨rfl, rfl⟩

/-- The value of r' at the row before a row of the same run, or before the next run. -/
theorem rs_prev {x : ℝ} {k j : ℕ} (h1 : k < j) (h : ∀ i, k ≤ i → i < j - 1 → ¬ (row α i).sw) :
    rs α x k (j-1) = -2 * Ch (row α (j-1)).d x * Ms α x k := by
  rcases Nat.eq_or_lt_of_le (show k ≤ j - 1 by omega) with h3 | h3
  · rw [← h3, rs_le le_rfl]
  · exact rs_same ⟨h3, h⟩

theorem mr_one (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < N) : mr α j = 1 :=
  ite_eq_right (hL.d_pos j h1 h2).ne'

/-- (4.30): a^{(k)} = B' - 𝒦 r'. -/
theorem planesource (hL : IsLen α N) (x : ℝ) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) : bs α x k j - KF α N x (rs α x k) j = as α x k j := by
  have h0 := hL.le_half
  have hz : rs α x k 0 = 0 := by rw [rs_le (Nat.zero_le k), Ms_zero, mul_zero]
  have hc := (Ch_pos (row α j).c x).ne'
  have hD := (Ch_pos (row α j).d x).ne'
  -- the terminal row
  have hlast : ¬ ((j:ℕ∞) < N) → (row α j).d = 0 ∧ mr α j = 2 ∧ ¬ (row α j).sw := by
    intro h3
    have h4 : N = j := le_antisymm (not_lt.1 h3) h2
    have h5 := (hL.last j h4).2
    exact ⟨h5, ite_eq_left h5, fun h6 => by rw [Step.sw, h5] at h6; exact lt_irrefl _ h6.1⟩
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · -- rows before k
    have h2' : (j:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast hjk) hk2
    have e1 : KF α N x (rs α x k) j = -2 * Ch (row α k).d x * KF α N x (Ms α x) j := by
      rw [← KF_mul]
      exact KF_congr (fun _ => rs_le (by omega)) (fun _ => rs_le (by omega)) (rs_le hjk.le)
    have e2 := KF_Ms hL x h1 h2'
    have e3 : bs α x k j = -2 * Ch (row α k).d x * Ms α x j := by
      unfold bs
      rw [mr_one hL h1 h2', rs_le hjk.le, ite_eq_right hjk.ne,
        ite_eq_right (fun h3 : NextRun α k j => absurd h3.1 (by omega))]
      ring
    have e4 : as α x k j = if (row α j).sw then
        -(row α j).σ * Ch (row α k).d x / (Ch (row α j).c x * Ch (row α j).d x) else 0 := by
      unfold as; rw [ite_eq_right hjk.ne]; simp only [hjk, true_and]
    have e5 : bs α x k j - KF α N x (rs α x k) j =
        -2 * Ch (row α k).d x * (Ms α x j - KF α N x (Ms α x) j) := by rw [e1, e3]; ring
    rw [e5, e2, e4]
    split_ifs
    · field_simp
    · ring
  · -- row k itself
    have hN := Ns_rec h0 x h1
    have hdA : (row α j).A = (row α j).d + (row α j).c := by unfold Step.d; ring
    have h2c := two_Ch (row α j).c (row α j).d x
    rw [show (row α j).c + (row α j).d = (row α j).A by rw [hdA]; ring] at h2c
    have e3 : bs α x j j = -2 * Ch (row α j).d x * Ms α x j / mr α j + Ns α x j := by
      unfold bs
      rw [rs_le le_rfl, ite_eq_left rfl, ite_eq_right (fun h3 : NextRun α j j => absurd h3.1 (lt_irrefl _)),
        add_zero]
    have e4 : as α x j j = -(row α j).σ / Ch (row α j).c x := ite_eq_left rfl
    rw [e3, e4, KF_first hz h1, rs_le (Nat.sub_le j 1), rs_le le_rfl]
    by_cases h3 : (j:ℕ∞) < N
    · rw [ite_eq_left h3, mr_one hL h1 h3]
      by_cases hs : (row α j).sw
      · have e5 : rs α x j (j+1) = 0 := rs_other (Nat.lt_succ_self j)
          fun h4 => h4.2 j le_rfl (Nat.lt_succ_self j) hs
        rw [e5, ite_eq_left hs]
        generalize Ms α x (j-1) = m0 at *
        generalize Ms α x j = m1 at *
        generalize Ns α x j = n1 at *
        generalize Ch ((row α j).c - (row α j).d) x = ce at *
        generalize Ch (row α j).c x = cc at *
        generalize Ch (row α j).d x = cd at *
        generalize Ch (row α j).A x = cA at *
        generalize (row α (j-1)).σ = τ at *
        generalize (row α j).σ = σ at *
        have e6 : ce = 2 * cc * cd - cA := by linear_combination -h2c
        subst e6
        field_simp
        linear_combination 2 * hN
      · have hs' : ¬ (row α j).d < (row α j).c := fun h4 => hs ⟨hL.d_pos j h1 h3, h4⟩
        obtain ⟨a1, _, a3⟩ := next_run h0 hs'
        have e5 : rs α x j (j+1) = -2 * Ch ((row α j).c - (row α j).d) x * Ms α x j := by
          have hrun : SameRun α j (j+1) := ⟨Nat.lt_succ_self j, fun i a b => by
            have : i = j := by omega
            rw [this]; exact hs⟩
          rw [rs_same hrun, a3, Ch_neg_sub]
        rw [e5, ite_eq_right hs, a1]
        generalize Ms α x (j-1) = m0 at *
        generalize Ms α x j = m1 at *
        generalize Ns α x j = n1 at *
        generalize Ch ((row α j).c - (row α j).d) x = ce at *
        generalize Ch (row α j).c x = cc at *
        generalize Ch (row α j).d x = cd at *
        generalize Ch (row α j).A x = cA at *
        generalize (row α (j-1)).σ = τ at *
        generalize (row α j).σ = σ at *
        have e6 : ce = 2 * cc * cd - cA := by linear_combination -h2c
        subst e6
        field_simp
        linear_combination hN
    · obtain ⟨b1, b2, b3⟩ := hlast h3
      have hAc : (row α j).A = (row α j).c := by rw [hdA, b1, zero_add]
      rw [ite_eq_right h3, ite_eq_right b3, b2, b1, Ch_zero]
      rw [b1, Ch_zero, hAc] at hN
      field_simp
      linear_combination hN
  · -- rows after k
    have hjm : 1 ≤ j - 1 := by omega
    have hj1 : j - 1 + 1 = j := by omega
    have e4 : as α x k j = 0 := by
      unfold as; rw [ite_eq_right hjk.ne', ite_eq_right (fun h3 => absurd h3.1 (by omega))]
    have hprev2 : ((j-1:ℕ):ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast (show j - 1 < j by omega)) h2
    rw [e4, KF_first hz h1]
    by_cases hsame : SameRun α k j
    · have hsp : ¬ (row α (j-1)).sw := hsame.2 (j-1) (by omega) (by omega)
      have hsp' : ¬ (row α (j-1)).d < (row α (j-1)).c := fun h4 => hsp ⟨hL.d_pos _ hjm hprev2, h4⟩
      obtain ⟨a1, a2, a3⟩ := next_run h0 hsp'
      rw [hj1] at a1 a2 a3
      have hσ := sg_sq α (j-1)
      have e3 : bs α x k j = -2 * Ch (row α j).d x * Ms α x k / mr α j := by
        unfold bs
        rw [rs_same hsame, ite_eq_right hjk.ne', ite_eq_right (fun h3 : NextRun α k j => hsp h3.2.1)]
        ring
      have e6 : rs α x k (j-1) = -2 * Ch ((row α j).c + (row α j).d) x * Ms α x k := by
        rw [rs_prev hjk (fun i a b => hsame.2 i a (by omega)),
          show (row α (j-1)).d = (row α j).c + (row α j).d by rw [a3, a1]; ring]
      have h2c := two_Ch (row α j).c (row α j).d x
      rw [e3, e6, a2, hσ, rs_same hsame]
      by_cases h3 : (j:ℕ∞) < N
      · rw [ite_eq_left h3, mr_one hL h1 h3]
        by_cases hs : (row α j).sw
        · have e5 : rs α x k (j+1) = 0 := rs_other (by omega) fun h4 => h4.2 j hjk.le (Nat.lt_succ_self j) hs
          rw [e5, ite_eq_left hs]
          field_simp
          linear_combination (-(2 * Ms α x k)) * h2c
        · have hs' : ¬ (row α j).d < (row α j).c := fun h4 => hs ⟨hL.d_pos j h1 h3, h4⟩
          obtain ⟨b1, _, b3⟩ := next_run h0 hs'
          have e5 : rs α x k (j+1) = -2 * Ch ((row α j).c - (row α j).d) x * Ms α x k := by
            rw [rs_same ⟨by omega, fun i a b => by
              rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with h4 | h4
              · exact hsame.2 i a h4
              · rw [h4]; exact hs⟩, b3, Ch_neg_sub]
          rw [e5, ite_eq_right hs, b1]
          field_simp
          linear_combination (-(Ms α x k)) * h2c
      · obtain ⟨b1, b2, b3⟩ := hlast h3
        rw [ite_eq_right h3, ite_eq_right b3, b2, b1, Ch_zero]
        simp only [add_zero]
        field_simp
        ring
    · rw [show rs α x k j = 0 from rs_other hjk hsame,
        show rs α x k (j+1) = 0 from rs_other (by omega) fun h4 => hsame ⟨hjk, fun i a b => h4.2 i a (by omega)⟩]
      by_cases hnext : NextRun α k j
      · obtain ⟨c1, c2⟩ := next_swap h0 hnext.2.1.2
        rw [hj1] at c1 c2
        have hσ := sg_sq α (j-1)
        have e3 : bs α x k j = Ms α x k := by
          unfold bs
          rw [rs_other hjk hsame, ite_eq_right hjk.ne', ite_eq_left hnext]; ring
        have hD' := (Ch_pos (row α (j-1)).d x).ne'
        rw [e3, rs_prev hjk hnext.2.2, c1, c2]
        simp only [mul_zero, ite_self]
        field_simp
        linear_combination (-(Ms α x k)) * hσ
      · have e6 : rs α x k (j-1) = 0 := by
          have hsw : ∀ (h5 : ∀ i, k ≤ i → i < j - 1 → ¬ (row α i).sw), False := by
            intro h5
            by_cases h6 : (row α (j-1)).sw
            · exact hnext ⟨hjk, h6, h5⟩
            · refine hsame ⟨hjk, fun i a b => ?_⟩
              rcases Nat.lt_or_eq_of_le (show i ≤ j - 1 by omega) with h7 | h7
              · exact h5 i a h7
              · rw [h7]; exact h6
          have h7 : k < j - 1 := by
            rcases Nat.eq_or_lt_of_le (show k ≤ j - 1 by omega) with h8 | h8
            · exact (hsw fun i a b => by omega).elim
            · exact h8
          exact rs_other h7 fun h8 => hsw h8.2
        have e3 : bs α x k j = 0 := by
          unfold bs
          rw [rs_other hjk hsame, ite_eq_right hjk.ne', ite_eq_right hnext]; ring
        rw [e3, e6]
        simp only [mul_zero, ite_self]
        ring

/-- f_{D_k} = -s_α r'_1 + Σ_j H_j a_j^{(k)}: the pairing of the extra pair with the density equation
gives the multiplier (4.28). -/
theorem fD_source (hL : IsLen α N) (x : ℝ) (F : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    fD α x F k = -(1 / (2 * Ch α x) * rs α x k 1 : ℝ) + ∑ j ∈ Finset.range (k+1), if 1 ≤ j then F j * as α x k j else 0 := by
  have hC := Ch_ne α x
  have e1 : rs α x k 1 = -2 * Ch (row α k).d x * Sh α x := by
    rw [rs_le hk]
    change _ * (1 * Sh (1 - (1 - α)) x) = _
    rw [sub_sub_cancel, one_mul]
  have e2 : ∑ j ∈ Finset.range (k+1), (if 1 ≤ j then F j * (as α x k j : ℂ) else 0) =
      (∑ j ∈ Finset.range k, if 1 ≤ j ∧ (row α j).sw then
        -(Ch (row α k).d x : ℂ) * ((row α j).σ * F j / (Ch (row α j).c x * Ch (row α j).d x)) else 0) -
          (row α k).σ * F k / Ch (row α k).c x := by
    rw [Finset.sum_range_succ, ite_eq_left hk]
    have e3 : as α x k k = -(row α k).σ / Ch (row α k).c x := ite_eq_left rfl
    rw [e3]
    have e4 : ∀ j ∈ Finset.range k, (if 1 ≤ j then F j * (as α x k j : ℂ) else 0) =
        if 1 ≤ j ∧ (row α j).sw then
        -(Ch (row α k).d x : ℂ) * ((row α j).σ * F j / (Ch (row α j).c x * Ch (row α j).d x)) else 0 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      by_cases h3 : 1 ≤ j
      · rw [ite_eq_left h3]
        unfold as
        rw [ite_eq_right hj'.ne]
        by_cases hs : (row α j).sw
        · rw [ite_eq_left ⟨hj', hs⟩, ite_eq_left ⟨h3, hs⟩]; push_cast; ring
        · rw [ite_eq_right (fun h => hs h.2), ite_eq_right (fun h => hs h.2)]; simp
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.1)]
    rw [Finset.sum_congr rfl e4]
    push_cast; ring
  rw [e2, e1]
  unfold fD Rb
  have e5 : ∑ j ∈ Finset.range k, (if 1 ≤ j ∧ (row α j).sw then
        -(Ch (row α k).d x : ℂ) * ((row α j).σ * F j / (Ch (row α j).c x * Ch (row α j).d x)) else 0) =
      -(Ch (row α k).d x : ℂ) * ∑ j ∈ Finset.range k, (if 1 ≤ j ∧ (row α j).sw then
        ((row α j).σ * F j / (Ch (row α j).c x * Ch (row α j).d x) : ℂ) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [e5]
  push_cast
  field_simp
  ring

/-- For the thermal pair, k = 1: ŝ_α r'_1 = S_{1-2α} - 2 ŝ_α S_{1-α}. -/
theorem thermal_source (α x : ℝ) :
    1 / (2 * Ch α x) * rs α x 1 1 = Sh (1-2*α) x - 2 * (1 / (2 * Ch α x) * Sh (1-α) x) := by
  have h := first_source α x
  have hC := (Ch_pos α x).ne'
  rw [rs_le le_rfl]
  have e1 : (row α 1).d = 1 - 2*α := by change 1 - α - α = _; ring
  have e2 : Ms α x 1 = Sh α x := by
    change 1 * Sh (1 - (1 - α)) x = _; rw [sub_sub_cancel, one_mul]
  rw [e1, e2]
  field_simp
  linear_combination h

/-- 2π sin(a) K_{1-2α}(0) = Δ = cos(a). -/
theorem thermal_delta (h0 : 0 < α) (h : α ≤ 1/2) :
    2 * π * Real.sin (π * α) * KK (1 - 2*α) 0 = Real.cos (π * α) := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin (π * α) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have e1 : Real.sin (π * (1 - 2*α)) = 2 * Real.sin (π * α) * Real.cos (π * α) := by
    rw [show π * (1 - 2*α) = π - 2 * (π * α) by ring, Real.sin_pi_sub, Real.sin_two_mul]
  have e2 : 1 + Real.cos (π * (1 - 2*α)) = 2 * Real.sin (π * α) ^ 2 := by
    rw [show π * (1 - 2*α) = π - 2 * (π * α) by ring, Real.cos_pi_sub, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (π * α); linarith
  unfold KK
  rw [Real.cosh_zero, e1, e2]
  field_simp

/-- The elimination in the proof of Proposition 4.6.  Let G be the transforms of the reduced
logarithms at the lengths of the table, with G = 0 at length one, and w_j = 2 C_c G_D - 2 C_d G_v.
Then G_u + G_{D+v} - 2 C_d G_v = (𝒦 w)_j on ordinary rows and G_u - G_v = (𝒦 w)_{J_*} at termination. -/
def wG (α x : ℝ) (G : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else
  2 * Ch (row α j).c x * G ((row α j).u + (row α j).v) - 2 * Ch (row α j).d x * G (row α j).v

/-- 2 C_c G_u = ε_j w_{j-1} + 2 C_A G_v. -/
theorem wG_prev (hL : IsLen α N) (x : ℝ) {G : ℕ → ℝ} (hG : G 1 = 0) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) : 2 * Ch (row α j).c x * G (row α j).u =
      (row α j).σ * (row α (j-1)).σ * wG α x G (j-1) + 2 * Ch (row α j).A x * G (row α j).v := by
  have h0 := hL.le_half
  rcases Nat.eq_or_lt_of_le h1 with h3 | h3
  · subst h3
    have e1 : (row α 1).u = 1 := rfl
    have e2 : (row α 1).v = 1 := rfl
    rw [e1, e2, hG, show 1 - 1 = 0 from rfl, wG, ite_eq_left rfl]; ring
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hn : n ≠ 0 := by omega
    have hσ := sg_sq α n
    rw [Nat.add_sub_cancel, wG, ite_eq_right hn, row_succ h0]
    by_cases hs : (row α n).d < (row α n).c
    · rw [Step.next_sw _ hs]
      change 2 * Ch (row α n).d x * G (row α n).v = -(row α n).σ * (row α n).σ * _ +
        2 * Ch (row α n).c x * G ((row α n).u + (row α n).v)
      linear_combination (-(2 * Ch (row α n).c x * G ((row α n).u + (row α n).v) -
        2 * Ch (row α n).d x * G (row α n).v)) * hσ * (-1)
    · rw [Step.next_not _ hs]
      change 2 * Ch (row α n).c x * G ((row α n).u + (row α n).v) = (row α n).σ * (row α n).σ * _ +
        2 * Ch (row α n).d x * G (row α n).v
      linear_combination (-(2 * Ch (row α n).c x * G ((row α n).u + (row α n).v) -
        2 * Ch (row α n).d x * G (row α n).v)) * hσ

theorem nearest_neighbour (hL : IsLen α N) (x : ℝ) {G : ℕ → ℝ} (hG : G 1 = 0) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) : KF α N x (wG α x G) j = if (j:ℕ∞) < N then
      G (row α j).u + G ((row α j).u + (row α j).v + (row α j).v) - 2 * Ch (row α j).d x * G (row α j).v
        else G (row α j).u - G (row α j).v := by
  have h0 := hL.le_half
  have hc := (Ch_pos (row α j).c x).ne'
  have hD := (Ch_pos (row α j).d x).ne'
  have hp := wG_prev hL x hG h1 h2
  have hw : wG α x G j = 2 * Ch (row α j).c x * G ((row α j).u + (row α j).v) -
      2 * Ch (row α j).d x * G (row α j).v := ite_eq_right (by omega)
  have hdA : (row α j).A = (row α j).c + (row α j).d := by unfold Step.d; ring
  have h2c := two_Ch (row α j).c (row α j).d x
  rw [← hdA] at h2c
  rw [KF_first (show wG α x G 0 = 0 from ite_eq_left rfl) h1, hw]
  by_cases h3 : (j:ℕ∞) < N
  · rw [ite_eq_left h3, ite_eq_left h3]
    have hw1 : wG α x G (j+1) = 2 * Ch (row α (j+1)).c x * G ((row α (j+1)).u + (row α (j+1)).v) -
      2 * Ch (row α (j+1)).d x * G (row α (j+1)).v := ite_eq_right (by omega)
    rw [hw1, next_length α h1]
    by_cases hs : (row α j).d < (row α j).c
    · have hs' : (row α j).sw := ⟨hL.d_pos j h1 h3, hs⟩
      rw [ite_eq_left hs', row_succ h0, Step.next_sw _ hs]
      change _ + 1 / (2 * Ch (row α j).d x) * (2 * Ch (row α j).d x * _ -
        2 * Ch ((row α j).c - (row α j).d) x * G ((row α j).u + (row α j).v)) + _ = _
      generalize G ((row α j).u + (row α j).v + (row α j).v) = g3 at *
      generalize G ((row α j).u + (row α j).v) = g2 at *
      generalize G (row α j).u = g0 at *
      generalize G (row α j).v = g1 at *
      generalize wG α x G (j-1) = w0 at *
      generalize Ch ((row α j).c - (row α j).d) x = ce at *
      generalize Ch (row α j).c x = cc at *
      generalize Ch (row α j).d x = cd at *
      generalize Ch (row α j).A x = cA at *
      field_simp
      linear_combination (-cd) * hp + (2 * cd * g1) * h2c
    · have hs' : ¬ (row α j).sw := fun h4 => hs h4.2
      rw [ite_eq_right hs', row_succ h0, Step.next_not _ hs]
      change _ + 1 / (2 * Ch (row α j).c x) * (2 * Ch (row α j).c x * _ -
        2 * Ch ((row α j).d - (row α j).c) x * G (row α j).v) + _ = _
      rw [Ch_neg_sub (row α j).d]
      generalize G ((row α j).u + (row α j).v + (row α j).v) = g3 at *
      generalize G (row α j).u = g0 at *
      generalize G (row α j).v = g1 at *
      generalize wG α x G (j-1) = w0 at *
      generalize Ch ((row α j).c - (row α j).d) x = ce at *
      generalize Ch (row α j).c x = cc at *
      generalize Ch (row α j).d x = cd at *
      generalize Ch (row α j).A x = cA at *
      field_simp
      linear_combination (-1) * hp + (2 * g1) * h2c
  · have h4 : N = j := le_antisymm (not_lt.1 h3) h2
    have h5 := (hL.last j h4).2
    have hs' : ¬ (row α j).sw := fun h6 => by rw [Step.sw, h5] at h6; exact lt_irrefl _ h6.1
    rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right hs']
    have hAc : (row α j).A = (row α j).c := by rw [hdA, h5, add_zero]
    rw [hAc] at hp
    field_simp
    linear_combination (-1) * hp

#print axioms planesource
#print axioms thermal_source
#print axioms thermal_delta
#print axioms fD_source
#print axioms nearest_neighbour
end XXZ.AnnalsGibbs.TBA.Plane
end
