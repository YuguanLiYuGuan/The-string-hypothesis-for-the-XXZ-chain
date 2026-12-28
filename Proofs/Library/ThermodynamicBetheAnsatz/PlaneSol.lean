import AnnalsGibbs.ClaudeTBAPlaneConv

/-!
The solution of (planeNL) in the first J rows of the table of α.  If the table is complete with
J rows it is the solution of Lemma 4.5.  If not, it is the solution with l = l⁰ after row J,
which is used in the limit of irrational angles.  The bounds do not depend on J, b, z.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- 4π b sin(πα). -/
def ampl (α b : ℝ) : ℝ := 4 * π * b * Real.sin (π * α)

/-- s_α as an element of L¹ ∩ C_b. -/
def srcE {α : ℝ} (h : 0 < α) : BInt := (den_sP h).toE

theorem srcE_fn {α : ℝ} (h : 0 < α) (x : ℝ) : (srcE h).fn x = sP α x := rfl

/-- κ_{1-2α, 1-α}, the majorant of the first row. -/
def topE {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) : BInt :=
  (den_kap (by linarith : (0:ℝ) ≤ 1-2*α) (by linarith : 1-2*α < 1-α)).toE

theorem topE_fn {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (x : ℝ) :
    (topE h0 h).fn x = kap (1-2*α) (1-α) x := rfl

/-- The constant max(1, 1/(2πα)) of the uniform bound. -/
def bdC (α : ℝ) : ℝ := max 1 (1 / (2*π*α))

theorem kap_top_le {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (x : ℝ) :
    kap (1-2*α) (1-α) x ≤ 1 / (2*π*α) := by
  have ha : 0 < 1 - α := by linarith
  refine (kap_le (by linarith : (0:ℝ) ≤ 1-2*α) (by linarith : 1-2*α < 1-α) x).trans ?_
  have e : π * (1-2*α) / (2*(1-α)) = π/2 - π*α/(2*(1-α)) := by field_simp; ring
  rw [e, Real.cos_pi_div_two_sub]
  have hle : π*α/(2*(1-α)) ≤ π/2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ 1-2*α)]
  have h1 := Real.mul_le_sin (by positivity : 0 ≤ π*α/(2*(1-α))) hle
  have h2 : 2/π * (π*α/(2*(1-α))) = α/(1-α) := by
    have := Real.pi_pos
    field_simp
  rw [h2] at h1
  have h3 : 0 < α/(1-α) := by positivity
  have h4 : 2*π*α ≤ 2*π*(1-α) * Real.sin (π*α/(2*(1-α))) := by
    calc 2*π*α = 2*π*(1-α) * (α/(1-α)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  exact one_div_le_one_div_of_le (by positivity) h4

theorem topE_norm {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) : ‖topE h0 h‖ ≤ bdC α := by
  have hd := den_kap (by linarith : (0:ℝ) ≤ 1-2*α) (by linarith : 1-2*α < 1-α)
  refine BInt.norm_le ?_ ?_
  · refine (BoundedContinuousFunction.norm_le (zero_le_one.trans (le_max_left _ _))).2 fun x => ?_
    rw [topE_fn, Real.norm_of_nonneg (hd.nonneg x)]
    exact (kap_top_le h0 h x).trans (le_max_right _ _)
  · have : ∫ x, |(topE h0 h).fn x| = 1 := by
      rw [← integral_kap (by linarith : (0:ℝ) ≤ 1-2*α) (by linarith : 1-2*α < 1-α)]
      exact integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg (hd.nonneg x))
    rw [this]; exact le_max_left _ _

variable {α : ℝ} {J : ℕ}

/-- κ_{1-2α,1-α} is the majorant. -/
theorem top_major (h : Adm α J) :
    (tableSys h).Major repE (srcE h.pos) (topE h.pos h.le_half) := by
  have h0 := h.pos
  have h2 := h.le_half
  have e : α + (1 - 2*α) = 1 - α := by ring
  have hD : 0 < 1 - 2*α → ∀ x, kap (1-2*α) (1-α) x =
      sP α x + mcv (dM α (1-2*α)) (kap (1-2*α) (1-α)) x := by
    intro hd x
    have := kap_step h0 hd x
    rwa [e] at this
  have hd1 : (row α 1).d = 1 - 2*α := by change 1 - α - α = _; ring
  refine ⟨BInt.nonneg_iff.2 fun x => (sP_pos h0 x).le,
    BInt.nonneg_iff.2 fun x => (kap_pos (by linarith) (by linarith) x).le, ?_, ?_, ?_⟩
  · intro hJ
    have hd := h.d_pos 1 le_rfl hJ
    rw [hd1] at hd
    refine BInt.ext_fn fun x => ?_
    have h3 : (tableSys h).s 2 ∗ (tableSys h).V 2 = dM α (1-2*α) := by
      have := next_dM (row α 1)
      rw [hd1] at this
      exact this
    have h4 : repE.cv ((tableSys h).s 2 ∗ (tableSys h).V 2) = repE.cv (dM α (1-2*α)) :=
      repE.cv_congr h3
    rw [h4]
    exact hD hd x
  · intro hJ h3
    subst hJ
    have hd : 1 - 2*α = 0 := by rw [← hd1]; exact h3
    refine BInt.ext_fn fun x => ?_
    change kap (1-2*α) (1-α) x = sP α x + sP α x
    rw [hd, show 1 - α = α by linarith]
    exact kap_zero h0 x
  · intro hJ h3
    subst hJ
    have hd : 0 < 1 - 2*α := lt_of_le_of_ne (by linarith) fun h4 => h3 (by
      change (row α 1).d = 0; rw [hd1, ← h4])
    have h5 : (tableSys h).P + (tableSys h).P' = dM α (1-2*α) := by
      have hc : (row α 1).c = α := rfl
      change (if (row α 1).sw then dM (row α 1).c (row α 1).d else 0) +
        (if ¬ (row α 1).sw ∧ 0 < (row α 1).d then dM (row α 1).c (row α 1).d else 0) = _
      rw [hd1, hc]
      by_cases hs : (row α 1).sw
      · rw [ite_eq_left hs, ite_eq_right fun h => h.1 hs, add_zero]
      · rw [ite_eq_right hs, ite_eq_left ⟨hs, hd⟩, zero_add]
    refine BInt.ext_fn fun x => ?_
    rw [repE.cv_congr h5]
    exact hD hd x

/-! ### The solution -/

/-- h - h⁰ in rows 1, …, J as a function of (b, z). -/
def Adm.Y (h : Adm α J) (p : ℝ × ℝ) : Sys.Tab J := (tableSys h).dh (srcE h.pos) (ampl α p.1, p.2)

/-- l - l⁰. -/
def Adm.W (h : Adm α J) (p : ℝ × ℝ) : Sys.Tab J := (tableSys h).dw (srcE h.pos) (ampl α p.1, p.2)

/-- T. -/
def Adm.T (h : Adm α J) (p : ℝ × ℝ) : Sys.Tab J := (tableSys h).dT (srcE h.pos) (ampl α p.1, p.2)

/-- H. -/
def Adm.H (h : Adm α J) (p : ℝ × ℝ) : Sys.Tab J := (tableSys h).dH (srcE h.pos) (ampl α p.1, p.2)

/-- l_j(x). -/
def Adm.l (h : Adm α J) (b z : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  lP0 α z j + (Sys.rowL j (h.W (b, z))).fn x

/-- T_j(x). -/
def Adm.t (h : Adm α J) (b z : ℝ) (j : ℕ) (x : ℝ) : ℝ := (Sys.rowL j (h.T (b, z))).fn x

/-- H_j(x). -/
def Adm.hol (h : Adm α J) (b z : ℝ) (j : ℕ) (x : ℝ) : ℝ := (Sys.rowL j (h.H (b, z))).fn x

theorem ampl_contDiff (α : ℝ) : ContDiff ℝ ω fun p : ℝ × ℝ => (ampl α p.1, p.2) :=
  ((contDiff_const.mul contDiff_fst).mul contDiff_const).prodMk contDiff_snd

theorem Adm.W_contDiff (h : Adm α J) (i : Fin J) : ContDiff ℝ ω fun p => h.W p i :=
  ((tableSys h).dw_contDiff _ i).comp (ampl_contDiff α)

theorem Adm.T_contDiff (h : Adm α J) (i : Fin J) : ContDiff ℝ ω fun p => h.T p i :=
  ((tableSys h).dT_contDiff _ i).comp (ampl_contDiff α)

theorem Adm.H_contDiff (h : Adm α J) (i : Fin J) : ContDiff ℝ ω fun p => h.H p i :=
  ((tableSys h).dH_contDiff _ i).comp (ampl_contDiff α)

/-- ∂_b (l - l⁰) = 4π sin(πα) σ_j T_j in L¹ ∩ C_b. -/
theorem Adm.hasDerivAt_W (h : Adm α J) (b z : ℝ) (i : Fin J) :
    HasDerivAt (fun b => h.W (b, z) i)
      ((4 * π * Real.sin (π * α) * (row α (i+1)).σ) • h.T (b, z) i) b := by
  have h1 := (tableSys h).hasDerivAt_dw (srcE h.pos) (ampl α b) z i
  have h2 : HasDerivAt (ampl α) (4 * π * Real.sin (π * α)) b := by
    have := ((hasDerivAt_id b).const_mul (4*π)).mul_const (Real.sin (π * α))
    rw [mul_one] at this
    exact this
  have h3 := h1.scomp b h2
  rw [smul_smul] at h3
  exact h3

theorem Adm.T_norm (h : Adm α J) (p : ℝ × ℝ) (i : Fin J) : ‖h.T p i‖ ≤ bdC α :=
  ((tableSys h).dT_norm _ rfl (top_major h) _ i).trans (topE_norm h.pos h.le_half)

theorem Adm.H_norm (h : Adm α J) (p : ℝ × ℝ) (i : Fin J) : ‖h.H p i‖ ≤ bdC α :=
  ((tableSys h).dH_norm _ rfl (top_major h) _ i).trans (topE_norm h.pos h.le_half)

theorem Adm.W_norm (h : Adm α J) (b z : ℝ) (i : Fin J) :
    ‖h.W (b, z) i‖ ≤ 4 * π * Real.sin (π * α) * bdC α * |b| := by
  have hs : 0 ≤ Real.sin (π * α) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le h.pos.le) (by nlinarith [Real.pi_pos, h.le_half])
  refine ((tableSys h).dw_norm _ rfl (top_major h) (ampl α b) z i).trans ?_
  have e : |ampl α b| = 4 * π * Real.sin (π * α) * |b| := by
    unfold ampl
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos (by positivity : 0 < 4*π)]; ring
  rw [e]
  calc _ ≤ 4 * π * Real.sin (π * α) * |b| * bdC α :=
        mul_le_mul_of_nonneg_left (topE_norm h.pos h.le_half) (by positivity)
    _ = _ := by ring

/-! ### The equations -/

/-- The operator of the system is 𝒦 on tables that vanish after row J. -/
theorem K_table {N : ℕ∞} (h : Adm α J) (hN : (J:ℕ∞) ≤ N) (Y : Sys.Tab J) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ J) : ((tableSys h).K repE (fun i => Sys.rowL i Y) j).fn =
      KB α N (fun i => (Sys.rowL i Y).fn) j := by
  have h0 : (Sys.rowL 0 Y).fn = 0 := by rw [Sys.rowL_zero]; rfl
  have h3 : (Sys.rowL (J+1) Y).fn = 0 := by
    have : Sys.rowL (J+1) Y = 0 := by
      unfold Sys.rowL; rw [dite_eq_right (by omega)]; rfl
    rw [this]; rfl
  rw [K_fn, KB_eq h hN h0 h1 h2, h3, map_zero, ite_self, add_zero]

theorem fn_rowL_e₁ (h : Adm α J) (c : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) :
    (Sys.rowL j (c • Sys.e₁ J (srcE h.pos))).fn x = if j = 1 then c * sP α x else 0 := by
  rw [map_smul, Sys.rowL_e₁ _ h1 h2]
  unfold Rows.inp
  split_ifs with h3
  · rfl
  · rw [smul_zero]; rfl

/-- h_j = h⁰_j + Y_j. -/
theorem Adm.hP_l (h : Adm α J) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) :
    hP α z j (h.l b z j x) = (row α j).refH z + (Sys.rowL j (h.Y (b, z))).fn x := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
  have h3 := (tableSys h).F_row ((tableSys h).sol_spec
    (z, ampl α b • Sys.e₁ J (srcE h.pos))) i x
  rw [tableSys_b₁ h h2, tableSys_b₂ h h2] at h3
  unfold Adm.l
  rw [hP_shift α z h1, Sys.rowL_succ, Sys.rowL_succ]
  exact congrArg _ h3.symm

/-- The first equation of (planeNL) in the rows 1, …, J. -/
theorem Adm.eq_l {N : ℕ∞} (h : Adm α J) (hL : IsLen α N) (hN : (J:ℕ∞) ≤ N) (b z : ℝ) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) : h.l b z j x =
      (if j = 1 then ampl α b * sP α x else 0) +
        KP α N (fun i y => (row α i).refH z + (Sys.rowL i (h.Y (b, z))).fn y) j x := by
  have hjN : (j:ℕ∞) ≤ N := le_trans (by exact_mod_cast h2) hN
  have e : KP α N (fun i y => (row α i).refH z + (Sys.rowL i (h.Y (b, z))).fn y) j x =
      KB α N (fun i => const ℝ ((row α i).refH z) + (Sys.rowL i (h.Y (b, z))).fn) j x :=
    KP_KB hL h1 hjN (fun i => const ℝ ((row α i).refH z) + (Sys.rowL i (h.Y (b, z))).fn) x
  rw [e, KB_add, KB_const hL z h1 hjN, ← K_table h hN _ h1 h2, add_apply, const_apply]
  obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
  unfold Adm.l
  have h3 : (Sys.rowL (i+1) (h.W (b, z))).fn x =
      ((tableSys h).K repE (fun i => Sys.rowL i (h.Y (b, z))) (i+1)).fn x +
        (Sys.rowL (i+1) (ampl α b • Sys.e₁ J (srcE h.pos))).fn x := by
    rw [Sys.rowL_succ]
    exact congrArg (fun f : BInt => f.fn x)
      ((tableSys h).dl_eq (ampl α b • Sys.e₁ J (srcE h.pos)) (h.Y (b, z)) i)
  rw [h3, fn_rowL_e₁ h _ h1 h2]
  ring

/-- H = Σ ∂_y Y. -/
theorem Adm.sg_hol (h : Adm α J) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) :
    (row α j).σ * h.hol b z j x =
      (Sys.rowL j ((tableSys h).rh (srcE h.pos) (ampl α b, z))).fn x := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
  unfold Adm.hol
  rw [Sys.rowL_succ, Sys.rowL_succ]
  change (row α (i+1)).σ * ((row α (i+1)).σ *
    ((tableSys h).rh (srcE h.pos) (ampl α b, z) i).fn x) = _
  rw [← mul_assoc, sg_sq, one_mul]

/-- The second equation of (planeNL) in the rows 1, …, J, with H = 0 after row J. -/
theorem Adm.eq_t {N : ℕ∞} (h : Adm α J) (hL : IsLen α N) (hN : (J:ℕ∞) ≤ N) (b z : ℝ) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) : h.t b z j x =
      (if j = 1 then sP α x else 0) + KPt α N (h.hol b z) j x := by
  have hjN : (j:ℕ∞) ≤ N := le_trans (by exact_mod_cast h2) hN
  set r := (tableSys h).rh (srcE h.pos) (ampl α b, z) with hr
  have e : KP α N (fun i y => (row α i).σ * h.hol b z i y) j x =
      KB α N (fun i => (Sys.rowL i r).fn) j x := by
    have e1 : ∀ i : ℕ, 1 ≤ i → ∀ y, (row α i).σ * h.hol b z i y = (Sys.rowL i r).fn y := by
      intro i hi y
      by_cases hiJ : i ≤ J
      · exact h.sg_hol b z hi hiJ y
      · have e2 : ∀ Y : Sys.Tab J, Sys.rowL i Y = 0 := fun Y => by
          unfold Sys.rowL; rw [dite_eq_right (by omega)]; rfl
        unfold Adm.hol
        rw [e2, e2]; exact mul_zero _
    rw [KP_congr (h' := fun i y => (Sys.rowL i r).fn y) (fun i hi _ y => e1 i hi y) h1 hjN x]
    exact KP_KB hL h1 hjN (fun i => (Sys.rowL i r).fn) x
  unfold KPt
  rw [e, ← K_table h hN _ h1 h2]
  obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
  unfold Adm.t
  rw [Sys.rowL_succ]
  change (row α (i+1)).σ * ((((tableSys h).KL i r) + Sys.e₁ J (srcE h.pos) i).fn x) = _
  rw [Sys.KL_apply]
  change (row α (i+1)).σ * (((tableSys h).K repE (fun i => Sys.rowL i r) (i+1)).fn x +
    (Sys.e₁ J (srcE h.pos) i).fn x) = _
  rw [mul_add, add_comm]
  congr 1
  have e3 := fn_rowL_e₁ h 1 h1 h2 x
  rw [one_smul, Sys.rowL_succ, one_mul] at e3
  rw [e3]
  split_ifs with h3
  · have : (row α (i+1)).σ = 1 := by rw [h3]; rfl
    rw [this, one_mul]
  · rw [mul_zero]

/-- The third equation of (planeNL). -/
theorem Adm.eq_hol (h : Adm α J) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) :
    h.hol b z j x = qP α z j (h.l b z j x) * h.t b z j x := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
  unfold Adm.hol Adm.t Adm.l
  rw [Sys.rowL_succ, Sys.rowL_succ, Sys.rowL_succ, qP_shift α z h1]
  have h3 : h.H (b, z) i = mulE ((tableSys h).dq (srcE h.pos) (ampl α b, z) (i+1)) (h.T (b, z) i) :=
    (tableSys h).dH_eq (srcE h.pos) (ampl α b, z) i
  rw [h3, mulE_apply]
  congr 1
  have h4 := (tableSys h).fil_apply z (ampl α b • Sys.e₁ J (srcE h.pos)) (h.Y (b, z)) i x
  rw [tableSys_b₁ h h2, tableSys_b₂ h h2] at h4
  exact h4

/-- The solution of (planeNL) for a complete table. -/
theorem Complete.planeSol (h : Complete α J) (b z : ℝ) :
    PlaneSol α J b z (h.toAdm.l b z) (h.toAdm.t b z) (h.toAdm.hol b z) where
  nl j h1 h2 x := by
    have h2' : j ≤ J := by exact_mod_cast h2
    rw [h.toAdm.eq_l h.isLen le_rfl b z h1 h2' x]
    refine congrArg₂ _ rfl (KP_congr (fun i hi hiJ y => ?_) h1 h2 x)
    exact (h.toAdm.hP_l b z hi (by exact_mod_cast hiJ) y).symm
  lin j h1 h2 x := h.toAdm.eq_t h.isLen le_rfl b z h1 (by exact_mod_cast h2) x
  hole j h1 h2 x := h.toAdm.eq_hol b z h1 (by exact_mod_cast h2) x

/-! ### Strict positivity -/

theorem qP_pos (α z : ℝ) (j : ℕ) (t : ℝ) : 0 < qP α z j t := by
  unfold qP thp thm
  split_ifs
  · rw [terminal_filling]
    have := Real.cosh_pos ((row α j).gam z)
    positivity
  · positivity

theorem Adm.pos_t (h : Adm α J) (b z : ℝ) : ∀ j, 1 ≤ j → j ≤ J → ∀ x,
    0 < h.t b z j x ∧ 0 < h.hol b z j x := by
  have hb := ((tableSys h).dens_bounds (srcE h.pos) rfl (top_major h) (ampl α b, z)).2
  intro j
  induction j with
  | zero => intro h1; omega
  | succ n ih =>
    intro h1 h2 x
    have key : 0 < h.t b z (n+1) x := by
      have h3 := BInt.le_iff.1 (hb ⟨n, by omega⟩).1 x
      have h4 : (h.T (b, z) ⟨n, by omega⟩).fn x = h.t b z (n+1) x := by
        unfold Adm.t; rw [Sys.rowL_of _ h1 h2]; rfl
      change _ ≤ (h.T (b, z) ⟨n, by omega⟩).fn x at h3
      rw [h4] at h3
      refine lt_of_lt_of_le ?_ h3
      change 0 < (Rows.inp (srcE h.pos) (n+1)).fn x +
        cvB (sM (row α (n+1)).c) (Sys.rowL n (h.H (b, z))).fn x
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have e1 : Sys.rowL 0 (h.H (b, z)) = 0 := Sys.rowL_zero _
        rw [e1]
        change 0 < sP α x + cvB _ 0 x
        rw [map_zero]
        exact add_pos_of_pos_of_nonneg (sP_pos h.pos x) le_rfl
      · have e1 : Rows.inp (srcE h.pos) (n+1) = 0 := ite_eq_right (by omega)
        have hc := (h.inv (n+1) h2).c_pos
        rw [e1, ← conv_sP hc]
        refine add_pos_of_nonneg_of_pos le_rfl (conv_pos (den_sP hc) (sP_pos hc) _ ?_ x)
        exact fun y => (ih hn (by omega) y).2
    refine ⟨key, ?_⟩
    rw [h.eq_hol b z h1 h2 x]
    exact mul_pos (qP_pos α z (n+1) _) key

#print axioms Complete.planeSol
#print axioms Adm.pos_t
end XXZ.AnnalsGibbs.TBA.Plane
end
