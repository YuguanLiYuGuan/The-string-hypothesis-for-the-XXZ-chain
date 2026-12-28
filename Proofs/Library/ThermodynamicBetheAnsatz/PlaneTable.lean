import AnnalsGibbs.ClaudeTBAPlaneSys

/-!
The matrix 𝒦 of (planeK) acting on bounded continuous functions, its value on the constant
solution, and the system of the elimination attached to the first J rows of the table of α.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- N is the number J* of rows of the table: the differences d_j are positive before N, and
d_N = 0 if N is finite. -/
structure IsLen (α : ℝ) (N : ℕ∞) : Prop where
  pos : 0 < α
  le_half : α ≤ 1/2
  d_pos : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) < N → 0 < (row α j).d
  last : ∀ J : ℕ, N = J → 1 ≤ J ∧ (row α J).d = 0

theorem Complete.isLen {α : ℝ} {J : ℕ} (h : Complete α J) : IsLen α J where
  pos := h.pos
  le_half := h.le_half
  d_pos j h1 h2 := h.d_pos j h1 (by exact_mod_cast h2)
  last J' hJ := by
    have : J = J' := by exact_mod_cast hJ
    subst this
    exact ⟨h.one_le, h.d_last⟩

theorem IsLen.adm {α : ℝ} {N : ℕ∞} (h : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    Adm α j :=
  ⟨h.pos, h.le_half, h1, fun i hi hij => h.d_pos i hi (lt_of_lt_of_le (by exact_mod_cast hij) h2)⟩

theorem IsLen.complete {α : ℝ} {J : ℕ} (h : IsLen α J) : Complete α J :=
  ⟨h.adm (h.last J rfl).1 le_rfl, (h.last J rfl).2⟩

/-! ### Convolution with the kernels -/

theorem conv_eq {f : ℝ → ℝ} (hf : Den f) (φ : ℝ → ℝ) (x : ℝ) : conv f φ x = mcv (dens f) φ x :=
  (mcv_dens hf φ x).symm

theorem conv_sP {c : ℝ} (hc : 0 < c) (φ : ℝ →ᵇ ℝ) (x : ℝ) :
    conv (sP c) φ x = cvB (sM c) φ x := by
  rw [conv_eq (den_sP hc)]
  change _ = mcv (sM c) φ x
  rw [sM_of hc]

theorem conv_dP {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (φ : ℝ →ᵇ ℝ) (x : ℝ) :
    conv (dP c d) φ x = cvB (dM c d) φ x := by
  rw [conv_eq (den_dP hc hd)]
  change _ = mcv (dM c d) φ x
  rw [dM_eq hc hd]

/-- 𝒦 on bounded continuous functions. -/
def KB (α : ℝ) (N : ℕ∞) (B : ℕ → ℝ →ᵇ ℝ) (j : ℕ) : ℝ →ᵇ ℝ :=
  (if 2 ≤ j then ((row α j).σ * (row α (j-1)).σ) • cvB (sM (row α j).c) (B (j-1)) else 0) +
  (if (j:ℕ∞) < N then cvB (sM (row α (j+1)).c) (B (j+1)) else 0) +
  (if (row α j).sw then cvB (dM (row α j).c (row α j).d) (B j) else 0)

variable {α : ℝ} {N : ℕ∞}

theorem KP_congr {h h' : ℕ → ℝ → ℝ} (hh : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ y, h i y = h' i y)
    {j : ℕ} (hj : 1 ≤ j) (hjN : (j:ℕ∞) ≤ N) (x : ℝ) : KP α N h j x = KP α N h' j x := by
  have e1 : (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * conv (sP (row α j).c) (h (j-1)) x
      else 0) = if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
        conv (sP (row α j).c) (h' (j-1)) x else 0 := by
    split_ifs with h2
    · rw [funext (hh (j-1) (by omega) ((by exact_mod_cast Nat.sub_le j 1 : ((j-1:ℕ):ℕ∞) ≤ j).trans hjN))]
    · rfl
  have e2 : (if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (h (j+1)) x else 0) =
      if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (h' (j+1)) x else 0 := by
    split_ifs with h2
    · rw [funext (hh (j+1) (by omega) (by exact_mod_cast Order.add_one_le_of_lt h2))]
    · rfl
  unfold KP
  rw [e1, e2, funext (hh j hj hjN)]

theorem KP_KB (h : IsLen α N) {j : ℕ} (hj : 1 ≤ j) (hjN : (j:ℕ∞) ≤ N) (B : ℕ → ℝ →ᵇ ℝ) (x : ℝ) :
    KP α N (fun i y => B i y) j x = KB α N B j x := by
  have hc := ((h.adm hj hjN).inv j le_rfl).c_pos
  unfold KP KB
  rw [add_apply, add_apply]
  congr 1
  · congr 1
    · split_ifs
      · rw [conv_sP hc]; rfl
      · rfl
    · split_ifs with h2
      · have h3 : ((j+1:ℕ):ℕ∞) ≤ N := by exact_mod_cast Order.add_one_le_of_lt h2
        rw [conv_sP ((h.adm (by omega) h3).inv (j+1) le_rfl).c_pos]
      · rfl
  · split_ifs with h2
    · rw [conv_dP hc h2.1]
    · rfl

theorem KB_add (B B' : ℕ → ℝ →ᵇ ℝ) (j : ℕ) :
    KB α N (fun i => B i + B' i) j = KB α N B j + KB α N B' j := by
  unfold KB
  split_ifs <;> simp only [map_add, smul_add, add_zero, zero_add] <;> abel

theorem KB_sub (B B' : ℕ → ℝ →ᵇ ℝ) (j : ℕ) :
    KB α N (fun i => B i - B' i) j = KB α N B j - KB α N B' j := by
  unfold KB
  split_ifs <;> simp only [map_sub, smul_sub, add_zero, zero_add, sub_zero] <;> abel

theorem KB_congr {B B' : ℕ → ℝ →ᵇ ℝ} (hh : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → B i = B' i)
    {j : ℕ} (hj : 1 ≤ j) (hjN : (j:ℕ∞) ≤ N) : KB α N B j = KB α N B' j := by
  unfold KB
  have e1 : (if 2 ≤ j then ((row α j).σ * (row α (j-1)).σ) • cvB (sM (row α j).c) (B (j-1))
      else 0) = if 2 ≤ j then ((row α j).σ * (row α (j-1)).σ) •
        cvB (sM (row α j).c) (B' (j-1)) else 0 := by
    split_ifs with h2
    · rw [hh (j-1) (by omega) ((by exact_mod_cast Nat.sub_le j 1 : ((j-1:ℕ):ℕ∞) ≤ j).trans hjN)]
    · rfl
  have e2 : (if (j:ℕ∞) < N then cvB (sM (row α (j+1)).c) (B (j+1)) else 0) =
      if (j:ℕ∞) < N then cvB (sM (row α (j+1)).c) (B' (j+1)) else 0 := by
    split_ifs with h2
    · rw [hh (j+1) (by omega) (by exact_mod_cast Order.add_one_le_of_lt h2)]
    · rfl
  rw [e1, e2, hh j hj hjN]

theorem sM_real {c : ℝ} (hc : 0 < c) : (sM c).real univ = 1 / 2 := by
  rw [sM_of hc, dens_real (den_sP hc), integral_sP hc]

/-- The constants satisfy l⁰ = 𝒦 h⁰. -/
theorem KB_const (h : IsLen α N) (z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hjN : (j:ℕ∞) ≤ N) :
    KB α N (fun i => const ℝ ((row α i).refH z)) j = const ℝ (lP0 α z j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hA := h.adm hj hjN
  have hI := hA.inv (i+1) le_rfl
  have hv := v_pos α (i+1)
  have hu := u_pos α (i+1) hj
  -- the coupling to the left
  have eL : ∀ x : ℝ, (if 2 ≤ i+1 then ((row α (i+1)).σ * (row α (i+1-1)).σ) •
      cvB (sM (row α (i+1)).c) (const ℝ ((row α (i+1-1)).refH z)) else 0 : ℝ →ᵇ ℝ) x =
        (row α (i+1)).refE z := by
    intro x
    have h1 : (row α (i+1)).refE z =
        (row α (i+1)).σ * (row α i).σ * ((row α i).refH z / 2) := by
      rw [row_succ h.le_half i]; exact Step.refE_next z (v_pos α i) (sg_sq α i)
    rw [h1, Nat.add_sub_cancel]
    split_ifs with h2
    · change _ * cvB _ _ x = _
      rw [cvB_const, sM_real hI.c_pos]; ring
    · have hi : i = 0 := by omega
      subst hi
      have h3 : (row α 0).refH z = 0 := by
        change 2 * Real.log (chi z (0+1) / chi z 1) = 0
        rw [zero_add, div_self (chi_pos z le_rfl).ne', Real.log_one, mul_zero]
      rw [h3, zero_div, mul_zero]; rfl
  refine BoundedContinuousFunction.ext fun x => ?_
  unfold KB
  rw [add_apply, add_apply, eL x, const_apply]
  by_cases hN : ((i+1:ℕ):ℕ∞) < N
  · have hd := h.d_pos (i+1) hj hN
    have h3 : ((i+1+1:ℕ):ℕ∞) ≤ N := by exact_mod_cast Order.add_one_le_of_lt hN
    have hc := ((h.adm (by omega) h3).inv (i+1+1) le_rfl).c_pos
    have h4 := Step.refH_next z hv hd
    rw [← row_succ h.le_half (i+1)] at h4
    rw [ite_eq_left hN, cvB_const, sM_real hc]
    unfold lP0
    rw [ite_eq_right hd.ne', Step.refL_eq z hu hv, ← h4]
    split_ifs with hs
    · rw [cvB_const, dM_mass _ _ hI.c_pos hs.1]; ring
    · change _ + _ + 0 = _; ring
  · have hN' : N = ((i+1:ℕ):ℕ∞) := le_antisymm (not_lt.1 hN) hjN
    have hd := (h.last (i+1) hN').2
    have hs : ¬ (row α (i+1)).sw := fun hs => hs.1.ne' hd
    rw [ite_eq_right hN, ite_eq_right hs]
    unfold lP0
    rw [ite_eq_left hd]
    change _ + 0 + 0 = _; ring

/-! ### The system of the first J rows -/

theorem next_dM (r : Step) : sM r.next.c ∗ kM r.next.d r.next.A = dM r.c r.d := by
  rw [Step.next_c, Step.next_A, Step.next_d]; rfl

theorem kM_row {r : Step} (h : r.Inv) (hd : 0 < r.d) :
    kM r.d r.A = sM r.c + dM r.c r.d ∗ kM r.d r.A := by
  have e : r.A = r.c + r.d := by unfold Step.d; ring
  have := kM_step h.c_pos hd
  rw [← e] at this
  exact this

variable {J : ℕ}

/-- The first J rows as a system for the elimination. -/
def tableSys (h : Adm α J) : Sys J where
  s j := sM (row α j).c
  V j := kM (row α j).d (row α j).A
  P := if (row α J).sw then dM (row α J).c (row α J).d else 0
  P' := if ¬ (row α J).sw ∧ 0 < (row α J).d then dM (row α J).c (row α J).d else 0
  sw j := (row α j).sw
  sg j := (row α j).σ
  two := (row α J).d = 0
  b₁ j := wt₁ α (min j J)
  b₂ j := wt₂ α (min j J)
  one_le := h.one_le
  fs _ := inferInstance
  fV _ := inferInstance
  fP := by split_ifs <;> infer_instance
  fP' := by split_ifs <;> infer_instance
  s_mass _ := sM_mass _
  V_mass _ := kM_mass _ _
  step j h1 h2 := by
    rw [row_succ h.le_half j, next_dM]
    exact kM_row (h.inv j h2.le) (h.d_pos j h1 h2)
  last_two hd := by
    refine ⟨ite_eq_right fun hs => hs.1.ne' hd, ?_⟩
    have hA : (row α J).A = (row α J).c := sub_eq_zero.1 hd
    rw [hd, hA]
    exact kM_zero (h.inv J le_rfl).c_pos
  last_one hd := by
    have hI := h.inv J le_rfl
    have hd' : 0 < (row α J).d := lt_of_le_of_ne hI.d_nonneg (Ne.symm hd)
    have e : ((if (row α J).sw then dM (row α J).c (row α J).d else 0) +
        if ¬ (row α J).sw ∧ 0 < (row α J).d then dM (row α J).c (row α J).d else 0) =
          dM (row α J).c (row α J).d := by
      by_cases hs : (row α J).sw
      · rw [ite_eq_left hs, ite_eq_right fun h => h.1 hs, add_zero]
      · rw [ite_eq_right hs, ite_eq_left ⟨hs, hd'⟩, zero_add]
    rw [e]
    exact ⟨(dM_mass _ _ hI.c_pos hd').le, kM_row hI hd'⟩
  sg_sq := sg_sq α
  sg_succ j _ h2 := sg_succ h h2
  wt j z := wt_wt α _ z
  b₂_zero j hj z := by
    refine ite_eq_right ?_
    rcases hj with hj | hj
    · rw [min_eq_left hj.le]; exact (h.d_pos' hj).ne'
    · rcases lt_or_ge j J with h1 | h1
      · rw [min_eq_left h1.le]; exact (h.d_pos' h1).ne'
      · rw [min_eq_right h1]; exact hj
  b₁_an _ := wt₁_contDiff α _
  b₂_an _ := wt₂_contDiff α _

theorem tableSys_b₁ (h : Adm α J) {j : ℕ} (hj : j ≤ J) (z : ℝ) :
    (tableSys h).b₁ j z = wt₁ α j z := by
  change wt₁ α (min j J) z = _; rw [min_eq_left hj]

theorem tableSys_b₂ (h : Adm α J) {j : ℕ} (hj : j ≤ J) (z : ℝ) :
    (tableSys h).b₂ j z = wt₂ α j z := by
  change wt₂ α (min j J) z = _; rw [min_eq_left hj]

/-- In the rows 1, …, J of a table with N ≥ J rows, 𝒦 is the operator of the system plus the
term from row J+1. -/
theorem KB_eq (h : Adm α J) (hN : (J:ℕ∞) ≤ N) {B : ℕ → ℝ →ᵇ ℝ} (h0 : B 0 = 0) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ J) : KB α N B j = (tableSys h).K repB B j +
      if j = J ∧ (J:ℕ∞) < N then cvB (sM (row α (J+1)).c) (B (J+1)) else 0 := by
  have eL : (if 2 ≤ j then ((row α j).σ * (row α (j-1)).σ) • cvB (sM (row α j).c) (B (j-1))
      else 0) = ((tableSys h).sg j * (tableSys h).sg (j-1)) •
        repB.cv ((tableSys h).s j) (B (j-1)) := by
    by_cases h3 : 2 ≤ j
    · rw [ite_eq_left h3]; rfl
    · have : j = 1 := by omega
      subst this
      rw [ite_eq_right h3, Nat.sub_self, h0, map_zero, smul_zero]
  unfold KB Sys.K
  rw [eL]
  by_cases h3 : j = J
  · subst h3
    have eP : (if (row α j).sw then cvB (dM (row α j).c (row α j).d) (B j) else 0) =
        repB.cv (tableSys h).P (B j) := by
      by_cases hs : (row α j).sw
      · have e : (tableSys h).P = dM (row α j).c (row α j).d := ite_eq_left hs
        rw [ite_eq_left hs, repB.cv_congr e]; rfl
      · have e : (tableSys h).P = 0 := ite_eq_right hs
        rw [ite_eq_right hs, repB.cv_eq_zero e]; rfl
    rw [eP, ite_eq_left (rfl : j = j)]
    have e : (if j = j ∧ (j:ℕ∞) < N then cvB (sM (row α (j+1)).c) (B (j+1)) else 0) =
        if (j:ℕ∞) < N then cvB (sM (row α (j+1)).c) (B (j+1)) else 0 := by
      split_ifs <;> tauto
    rw [e]; abel
  · have hlt : j < J := lt_of_le_of_ne h2 h3
    have hltN : (j:ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast hlt) hN
    have eP : (if (row α j).sw then cvB (dM (row α j).c (row α j).d) (B j) else 0) =
        if (tableSys h).sw j then
          repB.cv ((tableSys h).s (j+1) ∗ (tableSys h).V (j+1)) (B j) else 0 := by
      have e : (tableSys h).s (j+1) ∗ (tableSys h).V (j+1) = dM (row α j).c (row α j).d := by
        change sM (row α (j+1)).c ∗ kM (row α (j+1)).d (row α (j+1)).A = _
        rw [row_succ h.le_half j, next_dM]
      by_cases hs : (row α j).sw
      · rw [ite_eq_left hs, ite_eq_left (show (tableSys h).sw j from hs), repB.cv_congr e]; rfl
      · rw [ite_eq_right hs, ite_eq_right (show ¬ (tableSys h).sw j from hs)]
    have eR : (if j = J ∧ (J:ℕ∞) < N then cvB (sM (row α (J+1)).c) (B (J+1)) else 0) = 0 :=
      ite_eq_right fun h => h3 h.1
    rw [eP, eR, ite_eq_left hltN, ite_eq_right h3, add_zero, add_assoc]
    rfl

/-- The operators on L¹ ∩ C_b and on C_b agree. -/
theorem K_fn (S : Sys J) (Y : ℕ → BInt) (j : ℕ) :
    (S.K repE Y j).fn = S.K repB (fun i => (Y i).fn) j := by
  unfold Sys.K
  split_ifs <;> rfl

#print axioms KB_const
#print axioms KB_eq
end XXZ.AnnalsGibbs.TBA.Plane
end
