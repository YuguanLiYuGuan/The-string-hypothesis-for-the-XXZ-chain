import AnnalsGibbs.ClaudeTBAInf

/-!
The solutions of (planeNL) in the rows 1, …, t as sequences of bounded continuous functions:
w = l - l⁰, Y = h - h⁰ and the signed holes R = Σ H.  The solutions of Lemma 4.5 and their
truncated analogues have this form, with pointwise bounds by the majorant
M₁ = κ_{1-2α,1-α}, M_{j+1} = κ_{d_{j+1},A_{j+1}} * M_j that do not depend on the number of rows.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- s_α as a bounded continuous function (zero for α ≤ 0). -/
def srcB (α : ℝ) : ℝ →ᵇ ℝ := if h : 0 < α then (den_sP h).toB else 0

theorem srcB_apply {α : ℝ} (h : 0 < α) (x : ℝ) : srcB α x = sP α x := by
  unfold srcB; rw [dite_eq_left h]; rfl

/-- c s_α e₁. -/
def inA (α c : ℝ) (j : ℕ) : ℝ →ᵇ ℝ := if j = 1 then c • srcB α else 0

theorem inA_apply {α : ℝ} (h : 0 < α) (c : ℝ) (j : ℕ) (x : ℝ) :
    inA α c j x = if j = 1 then c * sP α x else 0 := by
  unfold inA
  split_ifs
  · change c * srcB α x = _; rw [srcB_apply h]
  · rfl

/-- The equations in the rows 1, …, t of the table of α, for w = l - l⁰, Y = h - h⁰, R = Σ H. -/
structure RSol (α : ℝ) (N : ℕ∞) (b z : ℝ) (t : ℕ) (w Y R : ℕ → ℝ →ᵇ ℝ) : Prop where
  Y0 : Y 0 = 0
  R0 : R 0 = 0
  phi_eq : ∀ i, 1 ≤ i → i ≤ t → ∀ x, Y i x = phi (wt₁ α i z) (wt₂ α i z) (w i x)
  w_eq : ∀ i, 1 ≤ i → i ≤ t → w i = KB α N Y i + inA α (ampl α b) i
  R_eq : ∀ i, 1 ≤ i → i ≤ t → ∀ x, R i x =
    fl (wt₁ α i z) (wt₂ α i z) (w i x) * (KB α N R i x + inA α 1 i x)

variable {α : ℝ} {N : ℕ∞} {b z : ℝ} {t : ℕ}

theorem RSol.mono {w Y R : ℕ → ℝ →ᵇ ℝ} (h : RSol α N b z t w Y R) {t' : ℕ} (ht : t' ≤ t) :
    RSol α N b z t' w Y R :=
  ⟨h.Y0, h.R0, fun i h1 h2 => h.phi_eq i h1 (h2.trans ht), fun i h1 h2 => h.w_eq i h1 (h2.trans ht),
    fun i h1 h2 => h.R_eq i h1 (h2.trans ht)⟩

/-- Bounded continuous solutions of the rows give solutions of (planeNL). -/
theorem RSol.planeSol (hL : IsLen α N) {w Y R : ℕ → ℝ →ᵇ ℝ}
    (h : ∀ t : ℕ, (t:ℕ∞) ≤ N → RSol α N b z t w Y R) :
    PlaneSol α N b z (fun j x => lP0 α z j + w j x)
      (fun j x => (if j = 1 then sP α x else 0) + (row α j).σ * KB α N R j x)
      (fun j x => (row α j).σ * R j x) where
  nl j h1 h2 x := by
    have e : KP α N (fun i y => hP α z i (lP0 α z i + w i y)) j x =
        KB α N (fun i => const ℝ ((row α i).refH z) + Y i) j x := by
      rw [← KP_KB hL h1 h2]
      refine KP_congr (h := fun i y => hP α z i (lP0 α z i + w i y))
        (h' := fun i y => (const ℝ ((row α i).refH z) + Y i) y) (fun i h3 h4 y => ?_) h1 h2 x
      rw [hP_shift α z h3, add_apply, const_apply, (h i h4).phi_eq i h3 le_rfl]
    rw [e, KB_add, KB_const hL z h1 h2, add_apply, const_apply, (h j h2).w_eq j h1 le_rfl,
      add_apply, inA_apply hL.pos]
    unfold ampl
    ring
  lin j h1 h2 x := by
    have e : KP α N (fun i y => (row α i).σ * ((row α i).σ * R i y)) j x = KB α N R j x := by
      rw [← KP_KB hL h1 h2]
      refine KP_congr (h := fun i y => (row α i).σ * ((row α i).σ * R i y))
        (h' := fun i y => R i y) (fun i h3 h4 y => ?_) h1 h2 x
      rw [← mul_assoc, sg_sq, one_mul]
    unfold KPt
    rw [e]
  hole j h1 h2 x := by
    rw [qP_shift α z h1, (h j h2).R_eq j h1 le_rfl x, inA_apply hL.pos, one_mul]
    have hs := sg_sq α j
    split_ifs with h3
    · have : (row α j).σ = 1 := by rw [h3]; rfl
      rw [this]; ring
    · ring

/-! ### The majorant -/

/-- M₁ = κ_{1-2α,1-α}, M_{j+1} = κ_{d_{j+1},A_{j+1}} * M_j. -/
def mj (h0 : 0 < α) (h : α ≤ 1/2) : ℕ → BInt
  | 0 => 0
  | 1 => topE h0 h
  | n+2 => cvE (kM (row α (n+2)).d (row α (n+2)).A) (mj h0 h (n+1))

theorem maj_mj {J : ℕ} (h : Adm α J) : ∀ n,
    (tableSys h).maj repE (topE h.pos h.le_half) n = mj h.pos h.le_half n
  | 0 => rfl
  | 1 => rfl
  | n+2 => congrArg (cvE (kM (row α (n+2)).d (row α (n+2)).A)) (maj_mj h (n+1))

theorem mj_norm (h0 : 0 < α) (h : α ≤ 1/2) : ∀ n, ‖mj h0 h n‖ ≤ bdC α
  | 0 => by rw [mj, norm_zero]; exact zero_le_one.trans (le_max_left _ _)
  | 1 => topE_norm h0 h
  | n+2 => by
    refine ((cvE (kM (row α (n+2)).d (row α (n+2)).A)).le_opNorm _).trans ?_
    calc _ ≤ 1 * bdC α := mul_le_mul ((cvE_norm _).trans (kM_mass _ _)) (mj_norm h0 h (n+1))
          (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

theorem mj_nonneg (h0 : 0 < α) (h : α ≤ 1/2) : ∀ n, 0 ≤ mj h0 h n
  | 0 => le_rfl
  | 1 => BInt.nonneg_iff.2 fun x => (kap_pos (by linarith) (by linarith) x).le
  | n+2 => cvE_pos _ _ (mj_nonneg h0 h (n+1))

/-- Pointwise bounds by the majorant. -/
structure RBd (h0 : 0 < α) (h : α ≤ 1/2) (N : ℕ∞) (b : ℝ) (t : ℕ) (w R : ℕ → ℝ →ᵇ ℝ) : Prop where
  w_le : ∀ i, 1 ≤ i → i ≤ t → ∀ x, |w i x| ≤ |ampl α b| * (mj h0 h i).fn x
  R_nonneg : ∀ i, 1 ≤ i → i ≤ t → ∀ x, 0 ≤ (row α i).σ * R i x
  R_le : ∀ i, 1 ≤ i → i ≤ t → ∀ x, (row α i).σ * R i x ≤ (mj h0 h i).fn x
  T_le : ∀ i, 1 ≤ i → i ≤ t → ∀ x,
    (if i = 1 then sP α x else 0) + (row α i).σ * KB α N R i x ≤ (mj h0 h i).fn x
  T_ge : ∀ i, 1 ≤ i → i ≤ t → ∀ x,
    (if i = 1 then sP α x else 0) + (row α (i-1)).σ * cvB (sM (row α i).c) (R (i-1)) x ≤
      (if i = 1 then sP α x else 0) + (row α i).σ * KB α N R i x

/-! ### The finite tables -/

variable {J : ℕ}

/-- l - l⁰, h - h⁰ and Σ H of Lemma 4.5, zero after row J. -/
def Adm.wB (h : Adm α J) (b z : ℝ) (i : ℕ) : ℝ →ᵇ ℝ := (Sys.rowL i (h.W (b, z))).fn
def Adm.YB (h : Adm α J) (b z : ℝ) (i : ℕ) : ℝ →ᵇ ℝ := (Sys.rowL i (h.Y (b, z))).fn
def Adm.RB (h : Adm α J) (b z : ℝ) (i : ℕ) : ℝ →ᵇ ℝ :=
  (Sys.rowL i ((tableSys h).rh (srcE h.pos) (ampl α b, z))).fn

theorem rowL_after (Y : Sys.Tab J) {i : ℕ} (hi : J < i) : Sys.rowL i Y = 0 := by
  unfold Sys.rowL; rw [dite_eq_right (by omega)]; rfl

theorem Adm.YB_after (h : Adm α J) (b z : ℝ) {i : ℕ} (hi : J < i) : h.YB b z i = 0 := by
  unfold Adm.YB; rw [rowL_after _ hi]; rfl

theorem Adm.RB_after (h : Adm α J) (b z : ℝ) {i : ℕ} (hi : J < i) : h.RB b z i = 0 := by
  unfold Adm.RB; rw [rowL_after _ hi]; rfl

theorem Adm.wB_after (h : Adm α J) (b z : ℝ) {i : ℕ} (hi : J < i) : h.wB b z i = 0 := by
  unfold Adm.wB; rw [rowL_after _ hi]; rfl

theorem rowL_e₁_fn (h : Adm α J) (c : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    (Sys.rowL j (c • Sys.e₁ J (srcE h.pos))).fn = inA α c j :=
  BoundedContinuousFunction.ext fun x => by
    rw [fn_rowL_e₁ h c h1 h2 x, inA_apply h.pos]

/-- The solutions of the first J rows, in a table with N ≥ J rows. -/
theorem Adm.rsol (h : Adm α J) (hN : (J:ℕ∞) ≤ N) (b z : ℝ) :
    RSol α N b z J (h.wB b z) (h.YB b z) (h.RB b z) where
  Y0 := by unfold Adm.YB; rw [Sys.rowL_zero]; rfl
  R0 := by unfold Adm.RB; rw [Sys.rowL_zero]; rfl
  phi_eq i h1 h2 x := by
    obtain ⟨k, rfl⟩ : ∃ k : Fin J, i = k + 1 := ⟨⟨i-1, by omega⟩, by simp; omega⟩
    have h3 := (tableSys h).F_row ((tableSys h).sol_spec
      (z, ampl α b • Sys.e₁ J (srcE h.pos))) k x
    rw [tableSys_b₁ h h2, tableSys_b₂ h h2] at h3
    unfold Adm.YB Adm.wB
    rw [Sys.rowL_succ, Sys.rowL_succ]
    exact h3
  w_eq i h1 h2 := by
    have e := rowL_e₁_fn h (ampl α b) h1 h2
    have e1 := K_table h hN (h.Y (b, z)) h1 h2
    obtain ⟨k, rfl⟩ : ∃ k : Fin J, i = k + 1 := ⟨⟨i-1, by omega⟩, by simp; omega⟩
    have h3 := congrArg BInt.fn
      ((tableSys h).dl_eq (ampl α b • Sys.e₁ J (srcE h.pos)) (h.Y (b, z)) k)
    rw [← e]
    unfold Adm.wB
    rw [Sys.rowL_succ]
    refine h3.trans ?_
    rw [BInt.fn_add, e1]
    rfl
  R_eq i h1 h2 x := by
    have e := rowL_e₁_fn h 1 h1 h2
    have e1 := K_table h hN ((tableSys h).rh (srcE h.pos) (ampl α b, z)) h1 h2
    obtain ⟨k, rfl⟩ : ∃ k : Fin J, i = k + 1 := ⟨⟨i-1, by omega⟩, by simp; omega⟩
    set r := (tableSys h).rh (srcE h.pos) (ampl α b, z) with hr
    have h3 : (tableSys h).dH (srcE h.pos) (ampl α b, z) k =
        mulE ((tableSys h).dq (srcE h.pos) (ampl α b, z) (k+1))
          ((tableSys h).dT (srcE h.pos) (ampl α b, z) k) :=
      (tableSys h).dH_eq (srcE h.pos) (ampl α b, z) k
    have h4 := (tableSys h).fil_apply z (ampl α b • Sys.e₁ J (srcE h.pos)) (h.Y (b, z)) k x
    rw [tableSys_b₁ h h2, tableSys_b₂ h h2] at h4
    have h5 : (row α (k+1)).σ * (r k).fn x = fl (wt₁ α (k+1) z) (wt₂ α (k+1) z) (h.wB b z (k+1) x) *
        ((row α (k+1)).σ * (((tableSys h).KL k r).fn x + (Sys.e₁ J (srcE h.pos) k).fn x)) := by
      have h6 := congrArg (fun f : BInt => f.fn x) h3
      have h7 : h.wB b z (k+1) x = ((tableSys h).dl (ampl α b • Sys.e₁ J (srcE h.pos))
          (h.Y (b, z)) k).fn x := by
        unfold Adm.wB; rw [Sys.rowL_succ]; rfl
      rw [h7, ← h4]
      exact h6
    have h8 : ((tableSys h).KL k r).fn x = KB α N (fun i => (Sys.rowL i r).fn) (k+1) x := by
      rw [Sys.KL_apply, e1]
    have h9 : (Sys.e₁ J (srcE h.pos) k).fn x = inA α 1 (k+1) x := by
      rw [← e, one_smul, Sys.rowL_succ]
    unfold Adm.RB
    rw [Sys.rowL_succ, ← h9]
    change (r k).fn x = _ * (KB α N (fun i => (Sys.rowL i r).fn) (k+1) x + _)
    rw [← h8]
    have hs := sg_sq α (k+1)
    linear_combination (row α (k+1)).σ * h5 + (fl (wt₁ α (k+1) z) (wt₂ α (k+1) z)
      (h.wB b z (k+1) x) * (((tableSys h).KL k r).fn x + (Sys.e₁ J (srcE h.pos) k).fn x) -
        (r k).fn x) * hs

theorem Adm.hol_RB (h : Adm α J) (b z : ℝ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ J) (x : ℝ) :
    h.hol b z i x = (row α i).σ * h.RB b z i x := by
  have h3 := h.sg_hol b z h1 h2 x
  have hs := sg_sq α i
  change _ = (row α i).σ * (Sys.rowL i ((tableSys h).rh (srcE h.pos) (ampl α b, z))).fn x
  rw [← h3, ← mul_assoc, hs, one_mul]

theorem Adm.rbd (h : Adm α J) (hL : IsLen α N) (hN : (J:ℕ∞) ≤ N) (b z : ℝ) :
    RBd h.pos h.le_half N b J (h.wB b z) (h.RB b z) := by
  have hb := (tableSys h).dens_bounds (srcE h.pos) rfl (top_major h)
  have hT : ∀ (y : ℝ) (k : Fin J) (x : ℝ), 0 ≤ ((tableSys h).dT (srcE h.pos) (y, z) k).fn x ∧
      ((tableSys h).dT (srcE h.pos) (y, z) k).fn x ≤ (mj h.pos h.le_half (k+1)).fn x := by
    intro y k x
    refine ⟨BInt.nonneg_iff.1 ((tableSys h).dT_nonneg (srcE h.pos) rfl (top_major h) (y, z) k) x, ?_⟩
    rw [← maj_mj h]
    exact BInt.le_iff.1 ((hb (y, z)).2 k).2 x
  -- the total density in terms of R
  have hTR : ∀ i, 1 ≤ i → i ≤ J → ∀ x, h.t b z i x =
      (if i = 1 then sP α x else 0) + (row α i).σ * KB α N (h.RB b z) i x := by
    intro i h1 h2 x
    have h3 := h.eq_t hL hN b z h1 h2 x
    have h4 : KPt α N (h.hol b z) i x = (row α i).σ * KB α N (h.RB b z) i x := by
      have h2' : (i:ℕ∞) ≤ N := le_trans (by exact_mod_cast h2) hN
      unfold KPt
      rw [← KP_KB hL h1 h2']
      congr 1
      refine KP_congr (h := fun i y => (row α i).σ * h.hol b z i y)
        (h' := fun i y => h.RB b z i y) (fun k h5 h6 y => ?_) h1 h2' x
      by_cases h7 : k ≤ J
      · rw [h.hol_RB b z h5 h7 y, ← mul_assoc, sg_sq, one_mul]
      · rw [h.RB_after b z (not_le.1 h7)]
        unfold Adm.hol
        rw [rowL_after _ (not_le.1 h7)]
        exact mul_zero _
    rw [← h4, ← h3]
  refine ⟨fun i h1 h2 x => ?_, fun i h1 h2 x => ?_, fun i h1 h2 x => ?_, fun i h1 h2 x => ?_,
    fun i h1 h2 x => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k : Fin J, i = k + 1 := ⟨⟨i-1, by omega⟩, by simp; omega⟩
    have h3 : ∀ y : ℝ, HasDerivAt (fun y => ((tableSys h).dw (srcE h.pos) (y, z) k).fn x)
        ((row α (k+1)).σ * ((tableSys h).dT (srcE h.pos) (y, z) k).fn x) y := fun y =>
      (ev x).hasFDerivAt.comp_hasDerivAt y ((tableSys h).hasDerivAt_dw (srcE h.pos) y z k)
    have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := 0)
      (y := ampl α b) (C := (mj h.pos h.le_half (k+1)).fn x)
      (fun y _ => (h3 y).hasDerivWithinAt) (fun y _ => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hT y k x).1]
        have : |(row α (k+1)).σ| = 1 := (tableSys h).sg_abs (k+1)
        rw [this, one_mul]; exact (hT y k x).2) convex_univ trivial trivial
    have h5 : ((tableSys h).dw (srcE h.pos) (0, z) k).fn x = 0 := by
      rw [(tableSys h).dw_zero]; rfl
    rw [h5, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at h4
    unfold Adm.wB
    rw [Sys.rowL_succ]
    exact h4
  · rw [← h.hol_RB b z h1 h2 x]
    exact BInt.nonneg_iff.1 ((hb (ampl α b, z)).1 i h2).1 x
  · rw [← h.hol_RB b z h1 h2 x, ← maj_mj h]
    exact BInt.le_iff.1 ((hb (ampl α b, z)).1 i h2).2 x
  · rw [← hTR i h1 h2 x]
    obtain ⟨k, rfl⟩ : ∃ k : Fin J, i = k + 1 := ⟨⟨i-1, by omega⟩, by simp; omega⟩
    unfold Adm.t
    rw [Sys.rowL_succ]
    exact (hT (ampl α b) k x).2
  · rw [← hTR i h1 h2 x]
    obtain ⟨k, rfl⟩ : ∃ k : Fin J, i = k + 1 := ⟨⟨i-1, by omega⟩, by simp; omega⟩
    have h3 := BInt.le_iff.1 ((hb (ampl α b, z)).2 k).1 x
    have h4 : h.t b z (k+1) x = ((tableSys h).dT (srcE h.pos) (ampl α b, z) k).fn x := by
      unfold Adm.t; rw [Sys.rowL_succ]; rfl
    have h5 : (Rows.inp (srcE h.pos) (k+1)).fn x = if (k:ℕ)+1 = 1 then sP α x else 0 := by
      unfold Rows.inp; split_ifs <;> rfl
    have h6 : (Sys.rowL k ((tableSys h).dH (srcE h.pos) (ampl α b, z))).fn =
        (row α k).σ • h.RB b z k := by
      refine BoundedContinuousFunction.ext fun y => ?_
      rcases Nat.eq_zero_or_pos (k:ℕ) with hk | hk
      · have e1 : h.RB b z k = 0 := by rw [hk]; exact (h.rsol hN b z).R0
        rw [e1, smul_zero, hk, Sys.rowL_zero]; rfl
      · exact h.hol_RB b z hk (by omega) y
    rw [h4, ← h5, Nat.add_sub_cancel]
    refine le_trans (le_of_eq ?_) h3
    change _ = (Rows.inp (srcE h.pos) (k+1)).fn x + cvB (sM (row α (k+1)).c)
      (Sys.rowL k ((tableSys h).dH (srcE h.pos) (ampl α b, z))).fn x
    rw [h6, map_smul]
    rfl

#print axioms Adm.rsol
#print axioms Adm.rbd
end XXZ.AnnalsGibbs.TBA.Plane
end
