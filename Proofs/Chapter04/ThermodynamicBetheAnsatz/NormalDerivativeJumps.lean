import AnnalsGibbs.ClaudeTBAPlaneEq
import AnnalsGibbs.ClaudeTBAInvert

/-!
The multipliers R_j^♭, f and X of (4.28) and the identities (4.35)–(4.37) that identify the jumps
on ordinary and terminal rows.  Everything is stated for the transforms of the holes of an
arbitrary competitor, in particular for the equilibrium solution.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### The multipliers -/

/-- R_j^♭ = S_α/C_α - Σ_{i<j} δ_i σ_i H_i/(C_{c_i} C_{d_i}). -/
def Rb (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ :=
  Sh α k / Ch α k - ∑ i ∈ Finset.range j, if 1 ≤ i ∧ (row α i).sw then
    (row α i).σ * F i / (Ch (row α i).c k * Ch (row α i).d k) else 0

/-- f_{D_j} = C_{d_j} R_j^♭ - σ_j H_j/C_{c_j}. -/
def fD (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ :=
  Ch (row α j).d k * Rb α k F j - (row α j).σ * F j / Ch (row α j).c k

/-- X_{D_j} = f_{D_j} + σ_j S_{d_j}. -/
def XD (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ := fD α k F j + (row α j).σ * Sh (row α j).d k

/-- The function f at the lengths u_j and v_j of the two triples of row j.  Initially
f_{1,0} = -S_{1-α} and f_{1,π} = S_α, and afterwards the new length D_j = u_j + v_j has f_{D_j}. -/
def fUV (α k : ℝ) (F : ℕ → ℂ) : ℕ → ℂ × ℂ
  | 0 => (0, 0)
  | 1 => (-(Sh (1-α) k), Sh α k)
  | n+2 => if (row α (n+1)).d < (row α (n+1)).c then ((fUV α k F (n+1)).2, fD α k F (n+1))
      else (fD α k F (n+1), (fUV α k F (n+1)).2)

/-- X_{u_j} = f_{u_j} + σ_j S_{A_j}. -/
def XU (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ := (fUV α k F j).1 + (row α j).σ * Sh (row α j).A k

/-- X_{v_j} = f_{v_j} - σ_j S_{c_j}. -/
def XV (α k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ := (fUV α k F j).2 - (row α j).σ * Sh (row α j).c k

variable {α : ℝ} {N : ℕ∞} {J : ℕ}

theorem Ch_ne (c k : ℝ) : ((Ch c k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Ch_pos c k).ne'

theorem Rb_succ (k : ℝ) (F : ℕ → ℂ) {j : ℕ} (h1 : 1 ≤ j) : Rb α k F (j+1) = Rb α k F j -
    if (row α j).sw then (row α j).σ * F j / (Ch (row α j).c k * Ch (row α j).d k) else 0 := by
  unfold Rb
  rw [Finset.sum_range_succ]
  simp only [h1, true_and]
  ring

/-- X vanishes for the two initial strings of length one. -/
theorem X_one (k : ℝ) (F : ℕ → ℂ) : XU α k F 1 = 0 ∧ XV α k F 1 = 0 := by
  constructor
  · change -((Sh (1-α) k : ℝ) : ℂ) + ((1:ℝ):ℂ) * ((Sh (1-α) k : ℝ) : ℂ) = 0
    push_cast; ring
  · change ((Sh α k : ℝ) : ℂ) - ((1:ℝ):ℂ) * ((Sh α k : ℝ) : ℂ) = 0
    push_cast; ring

/-- The two triples of the next row carry the values of X at v_j and at the new length D_j. -/
theorem X_next (k : ℝ) (F : ℕ → ℂ) {j : ℕ} (h1 : 1 ≤ j) :
    (XU α k F (j+1), XV α k F (j+1)) = if (row α j).d < (row α j).c then
      (XV α k F j, XD α k F j) else (XD α k F j, XV α k F j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have e : row α (n+1+1) = (row α (n+1)).next := rfl
  have e2 : fUV α k F (n+1+1) = if (row α (n+1)).d < (row α (n+1)).c then
    ((fUV α k F (n+1)).2, fD α k F (n+1)) else (fD α k F (n+1), (fUV α k F (n+1)).2) := rfl
  unfold XU XV XD
  rw [e, e2]
  by_cases hs : (row α (n+1)).d < (row α (n+1)).c
  · rw [ite_eq_left hs, ite_eq_left hs, Step.next_sw _ hs]
    refine Prod.ext ?_ ?_
    · change _ + ((-(row α (n+1)).σ : ℝ) : ℂ) * _ = _
      push_cast; ring
    · change _ - ((-(row α (n+1)).σ : ℝ) : ℂ) * _ = _
      push_cast; ring
  · rw [ite_eq_right hs, ite_eq_right hs, Step.next_not _ hs]

/-- The new length of row j+1 is D_j + v_j. -/
theorem next_length (α : ℝ) {j : ℕ} (h1 : 1 ≤ j) :
    (row α (j+1)).u + (row α (j+1)).v = (row α j).u + (row α j).v + (row α j).v := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have e : row α (n+1+1) = (row α (n+1)).next := rfl
  rw [e]
  by_cases hs : (row α (n+1)).d < (row α (n+1)).c
  · rw [Step.next_sw _ hs]; exact add_comm _ _
  · rw [Step.next_not _ hs]

theorem sw_iff (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < J) :
    (row α j).sw ↔ (row α j).d < (row α j).c :=
  ⟨fun h => h.2, fun h3 => ⟨h.d_pos j h1 h2, h3⟩⟩

theorem Sh_addition (A c k : ℝ) : Sh (A + c) k = Sh A k * Ch c k + Ch A k * Sh c k := by
  have h := Sh_sub A (-c) k
  have e : Ch (-c) k = Ch c k := by
    unfold Ch; rw [show π * -c * k = -(π*c*k) by ring, Real.cosh_neg]
  rw [sub_neg_eq_add, Sh_odd, e] at h
  linarith

/-- f_v = C_c R_j^♭ and f_u = C_A R_j^♭ - σ_j H_{j-1}/C_c, with H_0 = 1. -/
theorem fUV_eq (h : Adm α J) (k : ℝ) {F : ℕ → ℂ} (h0 : F 0 = 1) : ∀ j, 1 ≤ j → j ≤ J →
    (fUV α k F j).1 = Ch (row α j).A k * Rb α k F j - (row α j).σ * F (j-1) / Ch (row α j).c k ∧
      (fUV α k F j).2 = Ch (row α j).c k * Rb α k F j
  | 0 => fun h1 => absurd h1 (by norm_num)
  | 1 => fun _ _ => by
    have hR : Rb α k F 1 = Sh α k / Ch α k := by simp [Rb]
    have hC := Ch_ne α k
    rw [hR]
    constructor
    · change -((Sh (1-α) k : ℝ) : ℂ) = ((Ch (1-α) k : ℝ) : ℂ) * (Sh α k / Ch α k) - ((1:ℝ):ℂ) * F 0 / Ch α k
      have h3 := Sh_addition (1-α) α k
      rw [sub_add_cancel, Sh_one] at h3
      have h4 : (1:ℂ) = Sh (1-α) k * Ch α k + Ch (1-α) k * Sh α k := by exact_mod_cast h3
      rw [h0]
      field_simp
      push_cast
      linear_combination h4
    · change ((Sh α k : ℝ) : ℂ) = ((Ch α k : ℝ) : ℂ) * (Sh α k / Ch α k)
      field_simp
  | n+2 => fun _ h2 => by
    obtain ⟨i1, i2⟩ := fUV_eq h k h0 (n+1) (by omega) (by omega)
    have e : row α (n+2) = (row α (n+1)).next := rfl
    have e2 : fUV α k F (n+2) = if (row α (n+1)).d < (row α (n+1)).c then
      ((fUV α k F (n+1)).2, fD α k F (n+1)) else (fD α k F (n+1), (fUV α k F (n+1)).2) := rfl
    have hC := Ch_ne (row α (n+1)).c k
    have hD := Ch_ne (row α (n+1)).d k
    rw [show n + 2 = n + 1 + 1 from rfl, Rb_succ k F (by omega), Nat.add_sub_cancel,
      show n + 1 + 1 = n + 2 from rfl, e, e2]
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · rw [ite_eq_left hs, Step.next_sw _ hs, ite_eq_left ((sw_iff h (by omega) (by omega)).2 hs)]
      constructor
      · change (fUV α k F (n+1)).2 = ((Ch (row α (n+1)).c k : ℝ) : ℂ) * _ -
          ((-(row α (n+1)).σ : ℝ) : ℂ) * F (n+1) / ((Ch (row α (n+1)).d k : ℝ) : ℂ)
        rw [i2]; push_cast; field_simp; ring
      · change fD α k F (n+1) = ((Ch (row α (n+1)).d k : ℝ) : ℂ) * _
        unfold fD; field_simp
    · have hs' : ¬ (row α (n+1)).sw := fun h3 => hs h3.2
      rw [ite_eq_right hs, Step.next_not _ hs, ite_eq_right hs', sub_zero]
      exact ⟨rfl, i2⟩

/-! ### The density equation in transform form -/

/-- The transform of T_j = (e₁ s_α + 𝒦ᵀ H)_j, with H_0 = 1. -/
def Tt (α : ℝ) (N : ℕ∞) (k : ℝ) (F : ℕ → ℂ) (j : ℕ) : ℂ :=
  1 / (2 * Ch (row α j).c k) * F (j-1) +
  (if (j:ℕ∞) < N then (row α j).σ * (row α (j+1)).σ * (1 / (2 * Ch (row α (j+1)).c k) * F (j+1)) else 0) +
  (if (row α j).sw then Ch ((row α j).c - (row α j).d) k /
    (2 * Ch (row α j).c k * Ch (row α j).d k) * F j else 0)

/-- (4.35): 2 C_c X_D - X_u - X_{D+v} = 2σ(T_j - H_j) on every row with a successor. -/
theorem X_row (hL : IsLen α N) (k : ℝ) {F : ℕ → ℂ} (h0 : F 0 = 1) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) < N) :
    2 * Ch (row α j).c k * XD α k F j - XU α k F j - XD α k F (j+1) =
      2 * (row α j).σ * (Tt α N k F j - F j) := by
  have hA := hL.adm (show 1 ≤ j + 1 by omega) (hL.succ_le h2)
  obtain ⟨i1, _⟩ := fUV_eq hA k h0 j h1 (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have e : row α (n+1+1) = (row α (n+1)).next := rfl
  have hσ : ((row α (n+1)).σ : ℂ) * (row α (n+1)).σ = 1 := by exact_mod_cast sg_sq α (n+1)
  have hC := Ch_ne (row α (n+1)).c k
  have hD := Ch_ne (row α (n+1)).d k
  have hAd : (row α (n+1)).A = (row α (n+1)).c + (row α (n+1)).d := by unfold Step.d; ring
  have hc1 : 2 * ((Ch (row α (n+1)).c k : ℝ) : ℂ) * Ch (row α (n+1)).d k =
      Ch (row α (n+1)).A k + Ch ((row α (n+1)).c - (row α (n+1)).d) k := by
    rw [hAd]; exact_mod_cast two_Ch _ _ k
  have hs1 : 2 * ((Ch (row α (n+1)).c k : ℝ) : ℂ) * Sh (row α (n+1)).d k =
      Sh (row α (n+1)).A k - Sh ((row α (n+1)).c - (row α (n+1)).d) k := by
    have h3 := Sh_add (row α (n+1)).d (row α (n+1)).c k
    have h4 := Sh_odd ((row α (n+1)).c - (row α (n+1)).d) k
    rw [neg_sub] at h4
    rw [h4, add_comm (row α (n+1)).d, ← hAd] at h3
    rw [sub_eq_add_neg]
    exact_mod_cast h3
  unfold XD XU Tt fD
  rw [i1, Rb_succ k F h1, ite_eq_left h2, e]
  by_cases hs : (row α (n+1)).d < (row α (n+1)).c
  · rw [Step.next_sw _ hs, ite_eq_left ((sw_iff hA h1 (by omega)).2 hs),
      ite_eq_left ((sw_iff hA h1 (by omega)).2 hs)]
    change _ - (((Ch ((row α (n+1)).c - (row α (n+1)).d) k : ℝ) : ℂ) * _ -
      ((-(row α (n+1)).σ : ℝ) : ℂ) * F (n+1+1) / ((Ch (row α (n+1)).d k : ℝ) : ℂ) +
        ((-(row α (n+1)).σ : ℝ) : ℂ) * ((Sh ((row α (n+1)).c - (row α (n+1)).d) k : ℝ) : ℂ)) =
      2 * ((row α (n+1)).σ : ℂ) * (_ + ((row α (n+1)).σ : ℂ) * ((-(row α (n+1)).σ : ℝ) : ℂ) *
        (1 / (2 * ((Ch (row α (n+1)).d k : ℝ) : ℂ)) * F (n+1+1)) + _ - F (n+1))
    push_cast
    generalize ((Ch (row α (n+1)).c k : ℝ) : ℂ) = cc at *
    generalize ((Ch (row α (n+1)).d k : ℝ) : ℂ) = cd at *
    generalize ((Ch (row α (n+1)).A k : ℝ) : ℂ) = cA at *
    generalize ((Ch ((row α (n+1)).c - (row α (n+1)).d) k : ℝ) : ℂ) = ce at *
    generalize ((Sh (row α (n+1)).A k : ℝ) : ℂ) = sA at *
    generalize ((Sh (row α (n+1)).d k : ℝ) : ℂ) = sd at *
    generalize ((Sh ((row α (n+1)).c - (row α (n+1)).d) k : ℝ) : ℂ) = se at *
    generalize ((row α (n+1)).σ : ℂ) = σ at *
    generalize Rb α k F (n+1) = R at *
    generalize F (n+1+1) = F2 at *
    generalize F (n+1) = F1 at *
    generalize F (n+1-1) = F0 at *
    have e1 : ce = 2 * cc * cd - cA := by linear_combination -hc1
    subst e1
    field_simp
    linear_combination (cc * cd * σ) * hs1 + (cc * F2 * σ) * hσ
  · have hs' : ¬ (row α (n+1)).sw := fun h3 => hs h3.2
    have h5 : ((Ch ((row α (n+1)).d - (row α (n+1)).c) k : ℝ) : ℂ) =
        ((Ch ((row α (n+1)).c - (row α (n+1)).d) k : ℝ) : ℂ) := by rw [Ch_neg_sub]
    have h6 : ((Sh ((row α (n+1)).d - (row α (n+1)).c) k : ℝ) : ℂ) =
        -((Sh ((row α (n+1)).c - (row α (n+1)).d) k : ℝ) : ℂ) := by
      rw [← neg_sub, Sh_odd]; push_cast; rfl
    rw [Step.next_not _ hs, ite_eq_right hs', ite_eq_right hs', sub_zero, add_zero]
    change _ - (((Ch ((row α (n+1)).d - (row α (n+1)).c) k : ℝ) : ℂ) * _ -
      ((row α (n+1)).σ : ℂ) * F (n+1+1) / ((Ch (row α (n+1)).c k : ℝ) : ℂ) +
        ((row α (n+1)).σ : ℂ) * ((Sh ((row α (n+1)).d - (row α (n+1)).c) k : ℝ) : ℂ)) =
      2 * ((row α (n+1)).σ : ℂ) * (_ + ((row α (n+1)).σ : ℂ) * ((row α (n+1)).σ : ℂ) *
        (1 / (2 * ((Ch (row α (n+1)).c k : ℝ) : ℂ)) * F (n+1+1)) - F (n+1))
    rw [h5, h6]
    generalize ((Ch (row α (n+1)).c k : ℝ) : ℂ) = cc at *
    generalize ((Ch (row α (n+1)).d k : ℝ) : ℂ) = cd at *
    generalize ((Ch (row α (n+1)).A k : ℝ) : ℂ) = cA at *
    generalize ((Ch ((row α (n+1)).c - (row α (n+1)).d) k : ℝ) : ℂ) = ce at *
    generalize ((Sh (row α (n+1)).A k : ℝ) : ℂ) = sA at *
    generalize ((Sh (row α (n+1)).d k : ℝ) : ℂ) = sd at *
    generalize ((Sh ((row α (n+1)).c - (row α (n+1)).d) k : ℝ) : ℂ) = se at *
    generalize ((row α (n+1)).σ : ℂ) = σ at *
    generalize Rb α k F (n+1) = R at *
    generalize F (n+1+1) = F2 at *
    generalize F (n+1) = F1 at *
    generalize F (n+1-1) = F0 at *
    have e1 : ce = 2 * cc * cd - cA := by linear_combination -hc1
    subst e1
    field_simp
    linear_combination (cc * σ) * hs1 - (σ * F2) * hσ

/-- (4.36) at the terminal row, where d = 0 and D = s. -/
theorem X_terminal (h : Complete α J) (k : ℝ) {F : ℕ → ℂ} (h0 : F 0 = 1) :
    (row α J).σ * Sh (row α J).c k + Ch (row α J).c k * XD α k F J - XU α k F J =
        (row α J).σ * (2 * Tt α J k F J - F J) ∧
      (row α J).σ * Sh (row α J).c k - Ch (row α J).c k * XD α k F J + XV α k F J =
        (row α J).σ * F J := by
  obtain ⟨i1, i2⟩ := fUV_eq h.toAdm k h0 J h.one_le le_rfl
  have hC := Ch_ne (row α J).c k
  have hd := h.d_last
  have hA : (row α J).A = (row α J).c := by unfold Step.d at hd; linarith
  have hs : ¬ (row α J).sw := fun h3 => by rw [Step.sw, hd] at h3; exact lt_irrefl _ h3.1
  have hS0 : ((Sh 0 k : ℝ) : ℂ) = 0 := by
    have : Sh 0 k = 0 := by unfold Sh; simp
    rw [this]; rfl
  have hC0 : ((Ch 0 k : ℝ) : ℂ) = 1 := by rw [Ch_zero]; rfl
  unfold XD XU XV Tt fD
  rw [i1, i2, ite_eq_right (lt_irrefl _), ite_eq_right hs, hd, hA, hS0, hC0]
  constructor
  · field_simp; ring
  · field_simp; ring

/-- (4.37): with W = T - ρ₊ - ρ₋ and H = T - ρ₊ + ρ₋. -/
theorem common_W (T ρ τ : ℝ) :
    T - (T - ρ + τ) / 2 = ρ + (T - ρ - τ) / 2 ∧ (T - ρ + τ) / 2 = τ + (T - ρ - τ) / 2 := by
  constructor <;> ring

/-! ### Competitors -/

/-- The transforms of the holes, with H_0 = δ_0. -/
def Fh (N : ℕ∞) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (k : ℝ) (j : ℕ) : ℂ :=
  if j = 0 then 1 else ft (holes N T ρ τ j) k

theorem Fh_of (N : ℕ∞) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (k : ℝ) {j : ℕ} (h : 1 ≤ j) :
    Fh N T ρ τ k j = ft (holes N T ρ τ j) k := ite_eq_right (by omega)

namespace Competitor
variable {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (C : Competitor α N T ρ τ)
include C

/-- The transform of the density equation. -/
theorem ft_T (hL : IsLen α N) (k : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    ft (T j) k = Tt α N k (Fh N T ρ τ k) j := by
  have hI := hL.adm h1 h2
  have hc := hL.c_pos h1 h2
  have i0 : Integrable fun x => if j = 1 then sP α x else 0 := by
    split_ifs
    · exact (den_sP hL.pos).int
    · exact integrable_zero _ _ _
  have hH : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → Integrable fun x => (row α i).σ * holes N T ρ τ i x :=
    fun i h1 h2 => (C.int_H h1 h2).const_mul _
  have i1 : Integrable fun x => if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (fun y => (row α (j-1)).σ * holes N T ρ τ (j-1) y) x else 0 := by
    split_ifs with h3
    · exact ((half_sP hc).int_conv (hH (j-1) (by omega)
        (le_trans (by exact_mod_cast Nat.sub_le j 1) h2))).const_mul _
    · exact integrable_zero _ _ _
  have i2 : Integrable fun x => if (j:ℕ∞) < N then
      conv (sP (row α (j+1)).c) (fun y => (row α (j+1)).σ * holes N T ρ τ (j+1) y) x else 0 := by
    split_ifs with h3
    · exact (half_sP (hL.c_pos (by omega) (hL.succ_le h3))).int_conv (hH (j+1) (by omega) (hL.succ_le h3))
    · exact integrable_zero _ _ _
  have i3 : Integrable fun x => if (row α j).sw then
      conv (dP (row α j).c (row α j).d) (fun y => (row α j).σ * holes N T ρ τ j y) x else 0 := by
    split_ifs with h3
    · exact (half_dP hc h3.1).int_conv (hH j h1 h2)
    · exact integrable_zero _ _ _
  have e : ft (T j) k = ft (fun x => (if j = 1 then sP α x else 0) + (row α j).σ *
      (((if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (fun y => (row α (j-1)).σ * holes N T ρ τ (j-1) y) x else 0) +
      (if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (fun y => (row α (j+1)).σ * holes N T ρ τ (j+1) y) x
        else 0)) +
      (if (row α j).sw then conv (dP (row α j).c (row α j).d) (fun y => (row α j).σ * holes N T ρ τ j y) x
        else 0))) k := by
    unfold ft
    refine integral_congr_ae ?_
    filter_upwards [C.eq j h1 h2] with x hx
    rw [hx]; rfl
  have i12 : Integrable fun x => (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (fun y => (row α (j-1)).σ * holes N T ρ τ (j-1) y) x else 0) +
      (if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (fun y => (row α (j+1)).σ * holes N T ρ τ (j+1) y) x
        else 0) := i1.add i2
  have i123 : Integrable fun x => (row α j).σ *
      (((if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (fun y => (row α (j-1)).σ * holes N T ρ τ (j-1) y) x else 0) +
      (if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (fun y => (row α (j+1)).σ * holes N T ρ τ (j+1) y) x
        else 0)) +
      (if (row α j).sw then conv (dP (row α j).c (row α j).d) (fun y => (row α j).σ * holes N T ρ τ j y) x
        else 0)) := (i12.add i3).const_mul _
  rw [e, ft_add i0 i123, ft_smul, ft_add i12 i3, ft_add i1 i2, ft_ite, ft_ite, ft_ite, ft_ite,
    ft_smul, ft_sP hL.pos]
  have hσ : ((row α j).σ : ℂ) * (row α j).σ = 1 := by exact_mod_cast sg_sq α j
  unfold Tt
  have t2 : (if (j:ℕ∞) < N then ft (conv (sP (row α (j+1)).c)
      (fun y => (row α (j+1)).σ * holes N T ρ τ (j+1) y)) k else 0) =
      if (j:ℕ∞) < N then ((row α (j+1)).σ : ℂ) * (1 / (2 * Ch (row α (j+1)).c k) *
        Fh N T ρ τ k (j+1)) else 0 := by
    split_ifs with h3
    · rw [ft_conv (den_sP (hL.c_pos (by omega) (hL.succ_le h3))).int
        (hH (j+1) (by omega) (hL.succ_le h3)), ft_smul, ft_sP (hL.c_pos (by omega) (hL.succ_le h3)),
        Fh_of _ _ _ _ _ (by omega)]
      push_cast; ring
    · rfl
  have t3 : (if (row α j).sw then ft (conv (dP (row α j).c (row α j).d)
      (fun y => (row α j).σ * holes N T ρ τ j y)) k else 0) =
      if (row α j).sw then ((row α j).σ : ℂ) * (Ch ((row α j).c - (row α j).d) k /
        (2 * Ch (row α j).c k * Ch (row α j).d k) * Fh N T ρ τ k j) else 0 := by
    split_ifs with h3
    · rw [ft_conv (den_dP hc h3.1).int (hH j h1 h2), ft_smul, ft_dP hc h3.1, Fh_of _ _ _ _ _ h1]
      push_cast; ring
    · rfl
  rw [t2, t3]
  have t1 : (if j = 1 then ((1 / (2 * Ch α k) : ℝ) : ℂ) else 0) + ((row α j).σ : ℂ) *
      (if 2 ≤ j then (((row α j).σ * (row α (j-1)).σ : ℝ) : ℂ) * ft (conv (sP (row α j).c)
        (fun y => (row α (j-1)).σ * holes N T ρ τ (j-1) y)) k else 0) =
      1 / (2 * Ch (row α j).c k) * Fh N T ρ τ k (j-1) := by
    by_cases h3 : j = 1
    · subst h3
      rw [ite_eq_left rfl, ite_eq_right (by norm_num)]
      change _ = 1 / (2 * ((Ch α k : ℝ) : ℂ)) * 1
      push_cast; ring
    · have h4 : ((j-1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.sub_le j 1) h2
      have hσ' : ((row α (j-1)).σ : ℂ) * (row α (j-1)).σ = 1 := by exact_mod_cast sg_sq α (j-1)
      rw [ite_eq_right h3, ite_eq_left (by omega), ft_conv (den_sP hc).int (hH (j-1) (by omega) h4),
        ft_smul, ft_sP hc, Fh_of _ _ _ _ _ (by omega)]
      push_cast
      linear_combination ((1 / (2 * (Ch (row α j).c k : ℂ))) * ft (holes N T ρ τ (j-1)) k *
        ((row α (j-1)).σ * (row α (j-1)).σ)) * hσ +
        ((1 / (2 * (Ch (row α j).c k : ℂ))) * ft (holes N T ρ τ (j-1)) k) * hσ'
  have u2 : ((row α j).σ : ℂ) * (if (j:ℕ∞) < N then ((row α (j+1)).σ : ℂ) *
      (1 / (2 * Ch (row α (j+1)).c k) * Fh N T ρ τ k (j+1)) else 0) =
      if (j:ℕ∞) < N then (row α j).σ * (row α (j+1)).σ * (1 / (2 * Ch (row α (j+1)).c k) *
        Fh N T ρ τ k (j+1)) else 0 := by split_ifs <;> ring
  have u3 : ((row α j).σ : ℂ) * (if (row α j).sw then ((row α j).σ : ℂ) *
      (Ch ((row α j).c - (row α j).d) k / (2 * Ch (row α j).c k * Ch (row α j).d k) *
        Fh N T ρ τ k j) else 0) =
      if (row α j).sw then Ch ((row α j).c - (row α j).d) k /
        (2 * Ch (row α j).c k * Ch (row α j).d k) * Fh N T ρ τ k j else 0 := by
    split_ifs
    · rw [← mul_assoc, hσ, one_mul]
    · rw [mul_zero]
  rw [← t1, ← u2, ← u3]
  ring

/-- (4.35) for a competitor: 2 C_c X_D - X_u - X_{D+v} = 2σ ρ̂_j on ordinary rows. -/
theorem jump_row (hL : IsLen α N) (k : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < N) :
    2 * Ch (row α j).c k * XD α k (Fh N T ρ τ k) j - XU α k (Fh N T ρ τ k) j -
      XD α k (Fh N T ρ τ k) (j+1) = 2 * (row α j).σ * ft (ρ j) k := by
  rw [X_row hL k (ite_eq_left rfl) h1 h2, ← C.ft_T hL k h1 h2.le, Fh_of _ _ _ _ _ h1]
  congr 1
  have e : holes N T ρ τ j = fun x => T j x + (-1) * ρ j x := funext fun x => by
    unfold holes; rw [ite_eq_right h2.ne]; ring
  rw [e, ft_add (C.int_T j h1 h2.le) ((C.int_ρ j h1 h2.le).const_mul _), ft_smul]
  push_cast; ring

/-- (4.36) for a competitor: σS_c + C_cX_s - X_u = σ(2T - H)^ and σS_c - C_cX_s + X_v = σĤ. -/
theorem jump_terminal (h : Complete α J) (hN : N = J) (k : ℝ) :
    (row α J).σ * Sh (row α J).c k + Ch (row α J).c k * XD α k (Fh N T ρ τ k) J -
        XU α k (Fh N T ρ τ k) J = (row α J).σ * (2 * ft (T J) k - ft (holes N T ρ τ J) k) ∧
      (row α J).σ * Sh (row α J).c k - Ch (row α J).c k * XD α k (Fh N T ρ τ k) J +
        XV α k (Fh N T ρ τ k) J = (row α J).σ * ft (holes N T ρ τ J) k := by
  subst hN
  have h1 := X_terminal h k (F := Fh J T ρ τ k) (ite_eq_left rfl)
  rw [C.ft_T h.isLen k h.one_le le_rfl, ← Fh_of J T ρ τ k h.one_le]
  exact h1

end Competitor

#print axioms X_row
#print axioms X_terminal
#print axioms Competitor.jump_row
#print axioms Competitor.jump_terminal
end XXZ.AnnalsGibbs.TBA.Plane
end
