import AnnalsGibbs.ClaudeTBABker

/-!
Inversion of the nearest-neighbour equations, (7.8), (7.10), (7.11).  The transforms of the kernels
B_ij between rows are Ĝ_i â_j - σ_i δ_ij for i ≤ j, and the vector j ↦ B_ji solves
b = 𝒦 b + σ_i 𝒦(δ_i).
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Symbols -/

/-- The symbol of 𝒦. -/
def KF (α : ℝ) (N : ℕ∞) (k : ℝ) (φ : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * (1 / (2 * Ch (row α j).c k) * φ (j-1)) else 0) +
  (if (j:ℕ∞) < N then 1 / (2 * Ch (row α (j+1)).c k) * φ (j+1) else 0) +
  (if (row α j).sw then Ch ((row α j).c - (row α j).d) k /
    (2 * Ch (row α j).c k * Ch (row α j).d k) * φ j else 0)

/-- â_j = σ_j S_{A_j}. -/
def ah (α : ℝ) (j : ℕ) (k : ℝ) : ℝ := (row α j).σ * Sh (row α j).A k

/-- G_j. -/
def Gh (α : ℝ) (j : ℕ) (k : ℝ) : ℝ := Gs (XY α j).1 (row α j).u k

theorem KF_sub (α : ℝ) (N : ℕ∞) (k : ℝ) (φ ψ : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    KF α N k (fun i => φ i - c * ψ i) j = KF α N k φ j - c * KF α N k ψ j := by
  unfold KF; split_ifs <;> ring

theorem KF_congr {α : ℝ} {N : ℕ∞} {k : ℝ} {φ ψ : ℕ → ℝ} {j : ℕ}
    (h1 : 2 ≤ j → φ (j-1) = ψ (j-1)) (h2 : (j:ℕ∞) < N → φ (j+1) = ψ (j+1)) (h3 : φ j = ψ j) :
    KF α N k φ j = KF α N k ψ j := by
  unfold KF
  rw [h3]
  congr 2
  · split_ifs with h
    · rw [h1 h]
    · rfl
  · split_ifs with h
    · rw [h2 h]
    · rfl

theorem KF_mul (α : ℝ) (N : ℕ∞) (k : ℝ) (φ : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    KF α N k (fun i => c * φ i) j = c * KF α N k φ j := by
  unfold KF; split_ifs <;> ring

variable {α : ℝ} {N : ℕ∞}

section KPft
variable (hL : IsLen α N) {h : ℕ → ℝ → ℝ} (hh : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → CI (h i))
include hL hh

theorem KP_parts {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    (2 ≤ j → CI (conv (sP (row α j).c) (h (j-1)))) ∧
    ((j:ℕ∞) < N → CI (conv (sP (row α (j+1)).c) (h (j+1)))) ∧
    ((row α j).sw → CI (conv (dP (row α j).c (row α j).d) (h j))) := by
  have hc := hL.c_pos h1 h2
  refine ⟨fun h3 => CI.conv (half_sP hc) (hh (j-1) (by omega)
      (le_trans (by exact_mod_cast Nat.sub_le j 1) h2)), fun h3 => ?_, fun h3 =>
      CI.conv (half_dP hc h3.1) (hh j h1 h2)⟩
  exact CI.conv (half_sP (hL.c_pos (by omega) (hL.succ_le h3))) (hh (j+1) (by omega) (hL.succ_le h3))

theorem ci_KP {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : CI (KP α N h j) := by
  obtain ⟨p1, p2, p3⟩ := KP_parts hL hh h1 h2
  exact ((CI.ite fun h3 => (p1 h3).smul _).add (CI.ite p2)).add (CI.ite p3)

theorem ft_KP {φ : ℕ → ℝ} {k : ℝ} (hφ : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ft (h i) k = (φ i : ℂ))
    {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : ft (KP α N h j) k = (KF α N k φ j : ℂ) := by
  obtain ⟨p1, p2, p3⟩ := KP_parts hL hh h1 h2
  have hc := hL.c_pos h1 h2
  have q1 : CI fun x => if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (h (j-1)) x else 0 := CI.ite fun h3 => (p1 h3).smul _
  have q2 : CI fun x => if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (h (j+1)) x else 0 := CI.ite p2
  have q3 : CI fun x => if (row α j).sw then conv (dP (row α j).c (row α j).d) (h j) x else 0 := CI.ite p3
  have e : KP α N h j = fun x => ((if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (h (j-1)) x else 0) +
      (if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (h (j+1)) x else 0)) +
      if (row α j).sw then conv (dP (row α j).c (row α j).d) (h j) x else 0 := rfl
  rw [e, ft_add (q1.add q2).int q3.int, ft_add q1.int q2.int, ft_ite, ft_ite, ft_ite]
  unfold KF
  push_cast
  congr 1
  · congr 1
    · split_ifs with h3
      · have h4 : ((j-1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.sub_le j 1) h2
        rw [ft_smul, ft_conv (den_sP hc).int (hh (j-1) (by omega) h4).int, ft_sP hc,
          hφ (j-1) (by omega) h4]
        push_cast; ring
      · rfl
    · split_ifs with h3
      · have h4 := hL.succ_le h3
        have hc' := hL.c_pos (show 1 ≤ j+1 by omega) h4
        rw [ft_conv (den_sP hc').int (hh (j+1) (by omega) h4).int, ft_sP hc', hφ (j+1) (by omega) h4]
        push_cast; ring
      · rfl
  · split_ifs with h3
    · rw [ft_conv (den_dP hc h3.1).int (hh j h1 h2).int, ft_dP hc h3.1, hφ j h1 h2]
      push_cast; ring
    · rfl

end KPft

/-! ### (7.10) and (7.11) -/

theorem Ch_neg_sub (a b k : ℝ) : Ch (a - b) k = Ch (b - a) k := by
  unfold Ch; rw [← Real.cosh_neg]; congr 1; ring

theorem Adm.pair2 {J : ℕ} (h : Adm α J) (k : ℝ) : ∀ j, 1 ≤ j → j ≤ J →
    Pair2 (row α j) (XY α j).1 (XY α j).2 k
  | 0 => fun h1 => absurd h1 (by norm_num)
  | 1 => fun _ _ => by
    unfold Pair2
    change Real.sinh (π*α*k) * Gs (fun l => if l = 0 then α else -α) 1 k +
      Real.sinh (π*(1-α)*k) * Gs (fun m => if m = 0 then 1 - α else -(1 - α)) 1 k =
        2 * Real.sinh (π*k) * Ch (1 - α - α) k
    have hG : ∀ y : ℝ, Gs (fun l => if l = 0 then y else -y) 1 k = 2 * Ch y k := by
      intro y
      unfold Gs trap
      rw [Finset.sum_range_one]
      change Ch y k + Ch (-y) k = _
      unfold Ch
      rw [show π * -y * k = -(π*y*k) by ring, Real.cosh_neg]; ring
    rw [hG, hG]
    unfold Ch
    rw [show π*(1-α)*k = π*k - π*α*k by ring, show π*(1-α-α)*k = π*k - π*α*k - π*α*k by ring]
    have h1 := Real.cosh_sq (π*α*k)
    rw [Real.sinh_sub, Real.cosh_sub (π*k - π*α*k), Real.cosh_sub, Real.sinh_sub]
    have h2 := Real.cosh_sq (π*k)
    linear_combination (-2 * Real.sinh (π*α*k) * Real.cosh (π*α*k)) * h2 +
      (2 * Real.sinh (π*k) * Real.cosh (π*k)) * h1 - (2 * Real.sinh (π*k) * Real.cosh (π*k)) * h1
  | n+2 => fun _ h2 => by
    have ih := h.pair2 k (n+1) (by omega) (by omega)
    have hp := phase_int α (n+1)
    have h3 := ih.next (h.arc (n+1) (by omega) (by omega)) (h.inv (n+1) (by omega))
      (u_pos α (n+1) (by omega)) (sg_cases α (n+1)) hp.1 hp.2
    have e1 : row α (n+2) = (row α (n+1)).next := rfl
    have e2 : XY α (n+2) = if (row α (n+1)).d < (row α (n+1)).c then
      ((XY α (n+1)).2, glue (row α (n+1)) (XY α (n+1)).1 (XY α (n+1)).2)
        else (glue (row α (n+1)) (XY α (n+1)).1 (XY α (n+1)).2, (XY α (n+1)).2) := rfl
    rw [e1, e2]
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · rw [ite_eq_left hs, Step.next_sw _ hs]
      exact (add_comm _ _).trans h3
    · rw [ite_eq_right hs, Step.next_not _ hs]
      refine h3.trans ?_
      change _ = 2 * Real.sinh (π*k) * Ch ((row α (n+1)).d - (row α (n+1)).c) k
      rw [Ch_neg_sub]

theorem sinh_mul_Sh (c k : ℝ) : Real.sinh (π*k) * Sh c k = Real.sinh (π*c*k) := by
  unfold Sh
  split_ifs with hk
  · subst hk; simp
  · exact mul_div_cancel₀ _ (sinh_ne hk)

theorem Sh_sub (A c k : ℝ) : Sh (A-c) k = Sh A k * Ch c k - Ch A k * Sh c k := by
  unfold Sh Ch
  split_ifs with hk
  · subst hk; simp
  · have := sinh_ne hk
    rw [show π*(A-c)*k = π*A*k - π*c*k by ring, Real.sinh_sub]
    field_simp

theorem Gs_zero (X : ℕ → ℝ) (m : ℕ) : Gs X m 0 = 2 * m := by
  unfold Gs trap Ch
  simp only [mul_zero, Real.cosh_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- (7.11), second identity: S_c G_u + S_A G_v = 2 C_d. -/
theorem Adm.pair_Sh {J : ℕ} (h : Adm α J) (k : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    Sh (row α j).c k * Gs (XY α j).1 (row α j).u k + Sh (row α j).A k * Gs (XY α j).2 (row α j).v k =
      2 * Ch (row α j).d k := by
  by_cases hk : k = 0
  · subst hk
    rw [Gs_zero, Gs_zero]
    have h3 := (h.inv j h2).det
    unfold Sh Ch
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_zero, Real.cosh_zero]
    linear_combination 2 * h3
  · have h3 := h.pair2 k j h1 h2
    unfold Pair2 at h3
    rw [← sinh_mul_Sh, ← sinh_mul_Sh] at h3
    refine mul_left_cancel₀ (sinh_ne hk) ?_
    linear_combination h3

/-- (7.10), second identity: r_j (â_j G_{j+1} - â_{j+1} G_j) = σ_j. -/
theorem wron (hL : IsLen α N) (k : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < N) :
    1 / (2 * Ch (row α (j+1)).c k) * (ah α j k * Gh α (j+1) k - ah α (j+1) k * Gh α j k) =
      (row α j).σ := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hA := hL.adm h1 h2.le
  have hI := hA.inv (n+1) le_rfl
  have hp := phase_int α (n+1)
  have hP := hA.pair_Sh k h1 le_rfl
  have hM := (hA.arc (n+1) h1 le_rfl).merge hI (u_pos α (n+1) h1) (sg_cases α (n+1)) hp.1 hp.2 k
  have e1 : row α (n+1+1) = (row α (n+1)).next := rfl
  have e2 : XY α (n+1+1) = if (row α (n+1)).d < (row α (n+1)).c then
    ((XY α (n+1)).2, glue (row α (n+1)) (XY α (n+1)).1 (XY α (n+1)).2)
      else (glue (row α (n+1)) (XY α (n+1)).1 (XY α (n+1)).2, (XY α (n+1)).2) := rfl
  unfold Gh ah
  rw [e1, e2]
  by_cases hs : (row α (n+1)).d < (row α (n+1)).c
  · rw [ite_eq_left hs, Step.next_sw _ hs]
    have hC := Ch_pos (row α (n+1)).d k
    change 1 / (2 * Ch (row α (n+1)).d k) * ((row α (n+1)).σ * Sh (row α (n+1)).A k *
      Gs (XY α (n+1)).2 (row α (n+1)).v k - -(row α (n+1)).σ * Sh (row α (n+1)).c k *
        Gs (XY α (n+1)).1 (row α (n+1)).u k) = _
    generalize Gs (XY α (n+1)).2 (row α (n+1)).v k = gv at hP ⊢
    generalize Gs (XY α (n+1)).1 (row α (n+1)).u k = gu at hP ⊢
    generalize Ch (row α (n+1)).d k = cd at hP hC ⊢
    field_simp
    linear_combination (row α (n+1)).σ * hP
  · rw [ite_eq_right hs, Step.next_not _ hs]
    have hC := Ch_pos (row α (n+1)).c k
    have h3 := Sh_sub (row α (n+1)).A (row α (n+1)).c k
    have h4 : (row α (n+1)).A - (row α (n+1)).c = (row α (n+1)).d := rfl
    rw [h4] at h3
    have h5 : Ch (row α (n+1)).A k * Ch (row α (n+1)).d k -
        Real.sinh (π*(row α (n+1)).A*k) * Real.sinh (π*(row α (n+1)).d*k) = Ch (row α (n+1)).c k := by
      unfold Ch
      rw [← Real.cosh_sub]; congr 1; rw [← h4]; ring
    rw [← sinh_mul_Sh, ← sinh_mul_Sh] at h5
    rw [← sinh_mul_Sh (row α (n+1)).d] at hM
    change 1 / (2 * Ch (row α (n+1)).c k) * ((row α (n+1)).σ * Sh (row α (n+1)).A k *
      Gs (glue (row α (n+1)) (XY α (n+1)).1 (XY α (n+1)).2) ((row α (n+1)).u + (row α (n+1)).v) k -
        (row α (n+1)).σ * Sh (row α (n+1)).d k * Gs (XY α (n+1)).1 (row α (n+1)).u k) = _
    rw [hM]
    generalize Gs (XY α (n+1)).2 (row α (n+1)).v k = gv at hP ⊢
    generalize Gs (XY α (n+1)).1 (row α (n+1)).u k = gu at hP ⊢
    generalize Ch (row α (n+1)).c k = cc at h3 h5 hC ⊢
    generalize Ch (row α (n+1)).A k = cA at h3 h5 ⊢
    generalize Ch (row α (n+1)).d k = cd at h5 hP ⊢
    generalize Sh (row α (n+1)).A k = sA at h3 h5 hP ⊢
    generalize Sh (row α (n+1)).c k = sc at h3 hP ⊢
    generalize Sh (row α (n+1)).d k = sd at h3 h5 ⊢
    generalize Real.sinh (π*k) = S at h5 ⊢
    field_simp
    linear_combination ((row α (n+1)).σ * cA) * hP + (2 * (row α (n+1)).σ) * h5 -
      ((row α (n+1)).σ * gu) * h3

/-! ### The vectors â and G -/

theorem ci_gK (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : CI fun x => gK α j x := by
  have h3 : (fun x => gK α j x) = fun x => (row α j).σ * Kd (row α j).A x := rfl
  rw [h3]
  exact ((den_Kd _).ci).smul _

theorem ft_gK (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (k : ℝ) :
    ft (fun x => gK α j x) k = (ah α j k : ℂ) := by
  have hI := (hL.adm h1 h2).inv j le_rfl
  have hA0 : 0 < (row α j).A := hI.c_pos.trans_le hI.c_le
  have hA := hL.A_lt h1 h2
  have h3 : (fun x => gK α j x) = fun x => (row α j).σ * Kd (row α j).A x := rfl
  rw [h3, ft_smul, Kd_of hA0 hA, ft_KK (by rwa [abs_of_pos hA0])]
  unfold ah; push_cast; rfl

/-- (I - 𝒦̂) â = e₁ ŝ_α. -/
theorem KF_ah (hL : IsLen α N) (k : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    KF α N k (fun i => ah α i k) j = ah α j k - if j = 1 then 1 / (2 * Ch α k) else 0 := by
  have h3 := ft_KP hL (h := fun i x => gK α i x) (fun i a b => ci_gK hL a b)
    (φ := fun i => ah α i k) (k := k) (fun i a b => ft_gK hL a b k) h1 h2
  have h4 : KP α N (fun i x => gK α i x) j = fun x => gK α j x + (-1) * (if j = 1 then sP α x else 0) :=
    funext fun x => by rw [gK_eq hL h1 h2]; ring
  have h5 : CI fun x => if j = 1 then sP α x else 0 := CI.ite fun _ => (den_sP hL.pos).ci
  rw [h4, ft_add (ci_gK hL h1 h2).int (h5.smul _).int, ft_gK hL h1 h2, ft_smul, ft_ite,
    ft_sP hL.pos] at h3
  have h6 : ((KF α N k (fun i => ah α i k) j : ℝ) : ℂ) =
      ((ah α j k - if j = 1 then 1 / (2 * Ch α k) else 0 : ℝ) : ℂ) := by
    rw [← h3]; split_ifs <;> · push_cast; ring
  exact_mod_cast h6

theorem Sh_pos {c : ℝ} (hc : 0 < c) (k : ℝ) : 0 < Sh c k := by
  unfold Sh
  split_ifs with hk
  · exact hc
  · rcases lt_or_gt_of_ne hk with h | h
    · refine div_pos_of_neg_of_neg (Real.sinh_neg_iff.2 ?_) (Real.sinh_neg_iff.2 ?_)
      · exact mul_neg_of_pos_of_neg (by positivity) h
      · exact mul_neg_of_pos_of_neg Real.pi_pos h
    · exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.sinh_pos_iff.2 (by positivity))

theorem ah_ne (hL : IsLen α N) (k : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : ah α j k ≠ 0 := by
  have hI := (hL.adm h1 h2).inv j le_rfl
  have h3 := Sh_pos (hI.c_pos.trans_le hI.c_le) k
  have h4 : (row α j).σ ≠ 0 := left_ne_zero_of_mul (sg_sq α j ▸ one_ne_zero)
  exact mul_ne_zero h4 h3.ne'

theorem Gh_one (α k : ℝ) : Gh α 1 k = 2 * Ch α k := by
  change Gs (fun l => if l = 0 then α else -α) 1 k = _
  unfold Gs trap
  rw [Finset.sum_range_one]
  change Ch α k + Ch (-α) k = _
  have : Ch (-α) k = Ch α k := by
    unfold Ch; rw [show π * -α * k = -(π*α*k) by ring, Real.cosh_neg]
  rw [this]; ring

/-- The Wronskian of the two vectors against 𝒦̂. -/
theorem KF_wron (α : ℝ) (N : ℕ∞) (k : ℝ) (a G : ℕ → ℝ) (j : ℕ) :
    a j * KF α N k G j - G j * KF α N k a j =
      (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
        (1 / (2 * Ch (row α j).c k) * (a j * G (j-1) - a (j-1) * G j)) else 0) +
      if (j:ℕ∞) < N then 1 / (2 * Ch (row α (j+1)).c k) * (a j * G (j+1) - a (j+1) * G j) else 0 := by
  unfold KF; split_ifs <;> ring

/-- The part of the previous row in the Wronskian. -/
theorem wron_prev (hL : IsLen α N) (k : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * (1 / (2 * Ch (row α j).c k) *
      (ah α j k * Gh α (j-1) k - ah α (j-1) k * Gh α j k)) else 0) =
        if j = 1 then 0 else -(row α j).σ := by
  by_cases h3 : 2 ≤ j
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [ite_eq_left h3, ite_eq_right (by omega), Nat.add_sub_cancel]
    have h4 : (n:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h2
    have h5 := wron hL k (show 1 ≤ n by omega) h4
    have h6 := sg_sq α n
    linear_combination (-((row α (n+1)).σ * (row α n).σ)) * h5 - (row α (n+1)).σ * h6
  · rw [ite_eq_right h3, ite_eq_left (by omega)]

/-- (I - 𝒦̂) G = 0 in every row with a successor. -/
theorem KF_Gh (hL : IsLen α N) (k : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < N) :
    KF α N k (fun i => Gh α i k) j = Gh α j k := by
  have h3 := KF_wron α N k (fun i => ah α i k) (fun i => Gh α i k) j
  rw [wron_prev hL k h1 h2.le, KF_ah hL k h1 h2.le, ite_eq_left h2, wron hL k h1 h2] at h3
  refine mul_left_cancel₀ (ah_ne hL k h1 h2.le) ?_
  by_cases h4 : j = 1
  · subst h4
    rw [ite_eq_left rfl, ite_eq_left rfl, Gh_one] at h3
    rw [Gh_one]
    have h5 : (row α 1).σ = 1 := rfl
    have h6 := Ch_pos α k
    rw [h5] at h3
    have h7 : 2 * Ch α k * (1 / (2 * Ch α k)) = 1 := by field_simp
    linear_combination h3 - h7
  · rw [ite_eq_right h4, ite_eq_right h4] at h3
    linear_combination h3

/-! ### The matrix M̂ -/

/-- M̂_ij = G_i â_j for i ≤ j, and symmetric (7.9). -/
def Mh (α k : ℝ) (i j : ℕ) : ℝ := if i ≤ j then Gh α i k * ah α j k else Gh α j k * ah α i k

/-- (I - 𝒦̂) M̂ = Σ. -/
theorem KF_Mh (hL : IsLen α N) (k : ℝ) {i j : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N) (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) :
    KF α N k (fun l => Mh α k l i) j = Mh α k j i - if j = i then (row α i).σ else 0 := by
  rcases lt_trichotomy j i with h3 | rfl | h3
  · -- above the diagonal the column is G times a constant
    have h4 : (j:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast h3) hi2
    have e : KF α N k (fun l => Mh α k l i) j = KF α N k (fun l => ah α i k * Gh α l k) j := by
      refine KF_congr (fun _ => ?_) (fun _ => ?_) ?_ <;>
      · simp only [Mh]; rw [ite_eq_left (by omega), mul_comm]
    rw [e, KF_mul, KF_Gh hL k h1 h4, ite_eq_right h3.ne]
    unfold Mh; rw [ite_eq_left h3.le]; ring
  · -- the diagonal
    have h3 := KF_wron α N k (fun l => ah α l k) (fun l => Mh α k l j) j
    have h4 := KF_ah hL k h1 h2
    have e1 : Mh α k j j = Gh α j k * ah α j k := ite_eq_left le_rfl
    have e2 : (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * (1 / (2 * Ch (row α j).c k) *
        (ah α j k * Mh α k (j-1) j - ah α (j-1) k * Mh α k j j)) else 0) =
        ah α j k * if j = 1 then 0 else -(row α j).σ := by
      rw [← wron_prev hL k h1 h2]
      split_ifs with h5
      · have : Mh α k (j-1) j = Gh α (j-1) k * ah α j k := ite_eq_left (Nat.sub_le j 1)
        rw [this, e1]; ring
      · rw [mul_zero]
    have e3 : (if (j:ℕ∞) < N then 1 / (2 * Ch (row α (j+1)).c k) *
        (ah α j k * Mh α k (j+1) j - ah α (j+1) k * Mh α k j j) else 0) = 0 := by
      split_ifs with h5
      · have : Mh α k (j+1) j = Gh α j k * ah α (j+1) k := ite_eq_right (by omega)
        rw [this, e1]; ring
      · rfl
    rw [e2, e3, h4, e1] at h3
    rw [ite_eq_left rfl, e1]
    refine mul_left_cancel₀ (ah_ne hL k h1 h2) ?_
    by_cases h4 : j = 1
    · subst h4
      rw [ite_eq_left rfl, ite_eq_left rfl, Gh_one] at h3
      rw [Gh_one]
      have h5 : (row α 1).σ = 1 := rfl
      have h6 := Ch_pos α k
      have h7 : 2 * Ch α k * (1 / (2 * Ch α k)) = 1 := by field_simp
      rw [h5]
      linear_combination h3 - ah α 1 k * h7
    · rw [ite_eq_right h4, ite_eq_right h4] at h3
      linear_combination h3
  · -- below the diagonal it is â times a constant
    have e : KF α N k (fun l => Mh α k l i) j = KF α N k (fun l => Gh α i k * ah α l k) j := by
      refine KF_congr (fun _ => ?_) (fun _ => ?_) ?_
      · simp only [Mh]
        rcases (show i ≤ j - 1 by omega).eq_or_lt with h5 | h5
        · rw [← h5, ite_eq_left le_rfl]
        · rw [ite_eq_right (by omega)]
      · simp only [Mh]; rw [ite_eq_right (by omega)]
      · simp only [Mh]; rw [ite_eq_right (by omega)]
    rw [e, KF_mul, KF_ah hL k h1 h2, ite_eq_right (by omega), ite_eq_right h3.ne', sub_zero, sub_zero]
    unfold Mh; rw [ite_eq_right (by omega)]

#print axioms wron
#print axioms KF_Mh
#print axioms ft_KP
#print axioms Adm.pair2
end XXZ.AnnalsGibbs.TBA.Plane
end
