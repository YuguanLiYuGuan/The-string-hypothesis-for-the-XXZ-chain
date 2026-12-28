import AnnalsGibbs.ClaudeTBAScatD

/-!
The equations (7.6) for the potentials and (7.7) for the pressure function, on finite and infinite
easy-plane tables.  Both come from the Green identity, tested with y_j = h_j + z u_j.  The
infinite sums converge since A_j ‖R_j‖_∞ is dominated by a telescoping sequence.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

variable {α : ℝ} {N : ℕ∞}

/-! ### The potentials of the species -/

/-- ℓ_j of the ordinary and + species: l_j, and l - γ in the terminal row. -/
def ellU (N : ℕ∞) (α b z : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  lE α b z j x - if (j:ℕ∞) = N then (row α j).gam z else 0

/-- ℓ_- = -l - γ. -/
def ellV (α b z : ℝ) (j : ℕ) (x : ℝ) : ℝ := -lE α b z j x - (row α j).gam z

/-- R_j = log(1 + e^{-ℓ_j}). -/
def RU (N : ℕ∞) (α b z : ℝ) (j : ℕ) (x : ℝ) : ℝ := soft (-ellU N α b z j x)
def RV (α b z : ℝ) (j : ℕ) (x : ℝ) : ℝ := soft (-ellV α b z j x)

theorem thE_ell (N : ℕ∞) (α b z : ℝ) (j : ℕ) (x : ℝ) :
    thE N α b z j x = (1 + Real.exp (ellU N α b z j x))⁻¹ := by
  unfold thE ellU
  split_ifs with h
  · rfl
  · rw [sub_zero]

theorem thm_ell (α b z : ℝ) (j : ℕ) (x : ℝ) :
    thm α z j (lE α b z j x) = (1 + Real.exp (ellV α b z j x))⁻¹ := rfl

theorem soft_sub (t : ℝ) : soft t - t = soft (-t) := by
  unfold soft
  have h1 : 0 < 1 + Real.exp (-t) := by positivity
  have h2 : 1 + Real.exp t = (1 + Real.exp (-t)) * Real.exp t := by
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
  rw [h2, Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- h_j = ℓ_j + R_j, with R_+ + R_- in the terminal row. -/
theorem hE_split (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    hE α b z j x = ellU N α b z j x + (RU N α b z j x + if (j:ℕ∞) = N then RV α b z j x else 0) := by
  rw [hE_apply α b z h1]
  unfold RU RV ellU ellV
  by_cases h3 : (j:ℕ∞) = N
  · have hd := (hL.last j h3.symm).2
    have e1 : hP α z j (lE α b z j x) = soft (lE α b z j x - (row α j).gam z) +
        soft (-lE α b z j x - (row α j).gam z) + lE α b z j x + (row α j).gam z := by
      unfold hP; rw [ite_eq_left hd]; exact terminal_soft _ _
    rw [ite_eq_left h3, ite_eq_left h3, e1]
    have e2 := soft_sub (lE α b z j x - (row α j).gam z)
    have e3 := soft_sub (-lE α b z j x - (row α j).gam z)
    linarith
  · have hd : (row α j).d ≠ 0 := (hL.d_pos j h1 (lt_of_le_of_ne h2 h3)).ne'
    have e1 : hP α z j (lE α b z j x) = soft (lE α b z j x) := by
      unfold hP; rw [ite_eq_right hd]; rfl
    rw [ite_eq_right h3, ite_eq_right h3, e1, sub_zero, add_zero, ← soft_sub]; ring

theorem continuous_RU (N : ℕ∞) (α b z : ℝ) (j : ℕ) : Continuous (RU N α b z j) := by
  have h : Continuous (lE α b z j) := map_continuous _
  exact continuous_soft.comp (h.sub continuous_const).neg

theorem continuous_RV (α b z : ℝ) (j : ℕ) : Continuous (RV α b z j) := by
  have h : Continuous (lE α b z j) := map_continuous _
  exact continuous_soft.comp (h.neg.sub continuous_const).neg

theorem bm_RU (N : ℕ∞) (α b z : ℝ) (j : ℕ) : BM (RU N α b z j) := by
  refine ⟨(continuous_RU N α b z j).measurable,
    soft (‖lE α b z j‖ + |if (j:ℕ∞) = N then (row α j).gam z else 0|), fun x => ?_⟩
  · unfold RU
    rw [Real.norm_of_nonneg (soft_pos _).le]
    refine soft_mono.monotone ?_
    unfold ellU
    have h1 := (abs_le.1 ((lE α b z j).norm_coe_le_norm x)).1
    have h2 := le_abs_self (if (j:ℕ∞) = N then (row α j).gam z else 0)
    linarith

theorem bm_RV (α b z : ℝ) (j : ℕ) : BM (RV α b z j) := by
  refine ⟨(continuous_RV α b z j).measurable, soft (‖lE α b z j‖ + |(row α j).gam z|), fun x => ?_⟩
  · unfold RV
    rw [Real.norm_of_nonneg (soft_pos _).le]
    refine soft_mono.monotone ?_
    unfold ellV
    have h1 := (abs_le.1 ((lE α b z j).norm_coe_le_norm x)).2
    have h2 := le_abs_self ((row α j).gam z)
    linarith

/-! ### The function y = h + z u -/

/-- y_j = h_j + z u_j. -/
def yE (α b z : ℝ) (j : ℕ) : ℝ →ᵇ ℝ := hE α b z j + z • const ℝ ((row α j).u : ℝ)

theorem yE_apply (α b z : ℝ) (j : ℕ) (x : ℝ) : yE α b z j x = hE α b z j x + z * (row α j).u := rfl

theorem KB_smul (c : ℝ) (B : ℕ → ℝ →ᵇ ℝ) (j : ℕ) :
    KB α N (fun i => c • B i) j = c • KB α N B j := by
  unfold KB
  split_ifs <;> simp only [map_smul, smul_add, smul_zero, smul_comm c]

theorem KP_yE (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    KP α N (fun i => yE α b z i) j x =
      KP α N (fun i => hE α b z i) j x + z * KP α N (fun i => const ℝ ((row α i).u : ℝ)) j x := by
  rw [KP_KB hL h1 h2 (yE α b z), KP_KB hL h1 h2 (hE α b z),
    KP_KB hL h1 h2 (fun i => const ℝ ((row α i).u : ℝ))]
  have e : KB α N (yE α b z) j = KB α N (hE α b z) j +
      z • KB α N (fun i => const ℝ ((row α i).u : ℝ)) j := by
    rw [← KB_smul, ← KB_add]; rfl
  rw [e]; rfl

/-- 𝒦y in terms of ℓ: (𝒦y)_i = ℓ_i + z u_i - δ_{i1} 4πb sin(πα) s_α. -/
theorem KP_yE_ell (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    KP α N (fun i => yE α b z i) j x =
      ellU N α b z j x + z * (row α j).u - if j = 1 then ampl α b * sP α x else 0 := by
  have hN := hL.eq_len
  have e1 := lE_eq hL.pos hL.le_half b z h1 (hN ▸ h2) x
  rw [← hN] at e1
  rw [KP_yE hL b z h1 h2]
  unfold ellU
  by_cases h3 : (j:ℕ∞) = N
  · subst h3
    rw [KP_len_last hL, ite_eq_left rfl]
    have : (row α j).gam z = ((row α j).u + (row α j).v) * z / 2 := by
      unfold Step.gam; push_cast; ring
    rw [this]; linarith
  · rw [KP_len hL h1 (lt_of_le_of_ne h2 h3), ite_eq_right h3]; linarith

/-- (7.13), first equation: (I - 𝒦) y = 4πb sin(πα) e₁ s_α + R̃. -/
theorem yE_res (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    yE α b z j x - KP α N (fun i => yE α b z i) j x =
      (RU N α b z j x + if (j:ℕ∞) = N then RV α b z j x else 0) +
        if j = 1 then ampl α b * sP α x else 0 := by
  rw [KP_yE_ell hL b z h1 h2, yE_apply, hE_split hL b z h1 h2]; ring

/-! ### The boundary term along the interchanges -/

theorem pair_abs_le' {k : ℝ → ℝ} (h : Half k) (φ : ℝ →ᵇ ℝ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    {H : ℝ → ℝ} (hH : Integrable H) :
    |∫ x, H x * conv k φ x| ≤ M / 2 * ∫ x, |H x| := by
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (mul_bdd_int hH (h.conv_bm φ)).abs (hH.abs.const_mul _) fun x => ?_
  change |H x * conv k φ x| ≤ M / 2 * |H x|
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (conv_abs_le h φ hM x) (abs_nonneg _)

theorem A_le_inv (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    (row α j).A ≤ ((row α j).v : ℝ)⁻¹ ∧ (row α j).c ≤ ((row α j).u : ℝ)⁻¹ := by
  have hI := (hL.adm h1 h2).inv j le_rfl
  have hv : (0:ℝ) < (row α j).v := by exact_mod_cast hI.v_pos
  have hu : (0:ℝ) < (row α j).u := by exact_mod_cast u_pos α j h1
  have h3 := hI.det
  have h4 := hI.c_pos
  have h5 : 0 < (row α j).A := h4.trans_le hI.c_le
  constructor
  · rw [← one_div, le_div_iff₀ hv]; nlinarith [mul_pos hu h4]
  · rw [← one_div, le_div_iff₀ hu]; nlinarith [mul_pos hv h5]

theorem bdy_yE_tendsto (hL : IsLen α ⊤) (b : ℝ) {z : ℝ} (hz : z ≤ 0) {ψ : ℕ → ℝ → ℝ}
    (hψ : ∀ j, 1 ≤ j → Integrable (ψ j)) {K : ℝ} (hK0 : 0 ≤ K) {i : ℕ}
    (hK : ∀ j, i < j → ∫ x, |ψ j x| ≤ K * (row α j).A) :
    Tendsto (fun t => bdy α ψ (yE α b z) (t+1)) (swf α) (𝓝 0) := by
  have h0 := hL.pos
  have h := hL.le_half
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * π * Real.sin (π * α) * |b| * bdC α := ⟨_, rfl⟩
  have hdev : ∀ j, ‖dev α b z j‖ ≤ D := fun j => by rw [hD]; exact dev_norm h0 h b z j
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hdev 0)
  have hv := (hL.isInf.tendsto_v h0 h).inv_tendsto_atTop.mono_left (swf_le (α := α))
  have hu := (hL.isInf.tendsto_u h0 h).inv_tendsto_atTop.mono_left (swf_le (α := α))
  have hlog := (Competitor.tendsto_log_div hL).mono_left (swf_le (α := α))
  have hlim : Tendsto (fun t => (Real.log 2 + D) * (K * ((row α t).v : ℝ)⁻¹) +
      (K * (Real.log (1 + (row α t).u) * ((row α t).u : ℝ)⁻¹) + D * (K * ((row α t).u : ℝ)⁻¹)))
      (swf α) (𝓝 0) := by
    have := ((hv.const_mul K).const_mul (Real.log 2 + D)).add
      ((hlog.const_mul K).add ((hu.const_mul K).const_mul D))
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [swf_sw, swf_ge (i+1), swf_ge 1] with t hs hti h1
  have hk := half_sP (hL.c_pos (show 1 ≤ t+1 by omega) le_top)
  have hsg : |(row α (t+1)).σ * (row α t).σ| = 1 := by
    have hs : ∀ i, |(row α i).σ| = 1 := fun i => by
      rcases sg_cases α i with h | h <;> rw [h] <;> norm_num
    rw [abs_mul, hs, hs, one_mul]
  have hu' : (row α (t+1)).u = (row α t).v := by rw [row_succ h, Step.next_sw _ hs.2]
  have hv' : (row α (t+1)).v = (row α t).u + (row α t).v := by rw [row_succ h, Step.next_sw _ hs.2]
  have hA' : (row α (t+1)).A = (row α t).c := by rw [row_succ h, Step.next_sw _ hs.2]
  have hv : (1:ℝ) ≤ (row α t).v := by exact_mod_cast v_pos α t
  have hu : (1:ℝ) ≤ (row α t).u := by exact_mod_cast u_pos α t h1
  have hzz : z = -|z| := by rw [abs_of_nonpos hz, neg_neg]
  have b1 : ∀ x, |yE α b z (t+1) x| ≤ 2 * Real.log 2 + 2 * D := fun x => by
    have h6 := hE_ref α b z (t+1) x
    have e : yE α b z (t+1) x = hE α b z (t+1) x - |z| * (row α (t+1)).u := by
      rw [yE_apply]; nth_rewrite 2 [hzz]; ring
    rw [e]
    refine h6.trans ?_
    rw [hu', hv']
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) zero_le_two)
      (mul_le_mul_of_nonneg_left (hdev _) zero_le_two)
    · push_cast; positivity
    · push_cast; rw [div_le_iff₀ (by positivity)]; linarith
  have b2 : ∀ x, |yE α b z t x| ≤ 2 * Real.log (1 + (row α t).u) + 2 * D := fun x => by
    have e : yE α b z t x = hE α b z t x - |z| * (row α t).u := by
      rw [yE_apply]; nth_rewrite 2 [hzz]; ring
    rw [e]
    refine (hE_ref α b z t x).trans (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_)
      zero_le_two) (mul_le_mul_of_nonneg_left (hdev _) zero_le_two))
    · positivity
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  have p1 := pair_abs_le' hk (yE α b z (t+1)) b1 (hψ t h1)
  have p2 := pair_abs_le' hk (yE α b z t) b2 (hψ (t+1) (by omega))
  have q1 := (hK t (by omega)).trans (mul_le_mul_of_nonneg_left (A_le_inv hL h1 le_top).1 hK0)
  have q2 := (hK (t+1) (by omega)).trans (mul_le_mul_of_nonneg_left
    (hA'.le.trans (A_le_inv hL h1 le_top).2) hK0)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlu : 0 ≤ Real.log (1 + (row α t).u) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs]
  unfold bdy
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, hsg, one_mul]
  refine add_le_add ?_ ?_
  · refine p1.trans ?_
    rw [show (2 * Real.log 2 + 2 * D) / 2 = Real.log 2 + D by ring]
    exact mul_le_mul_of_nonneg_left q1 (by positivity)
  · refine p2.trans ?_
    rw [show (2 * Real.log (1 + (row α t).u) + 2 * D) / 2 = Real.log (1 + (row α t).u) + D by ring]
    refine (mul_le_mul_of_nonneg_left q2 (by positivity)).trans (le_of_eq ?_)
    ring

/-! ### (7.6) on truncations -/

theorem CI.bm {f : ℝ → ℝ} (h : CI f) : BM f := ⟨h.cont.measurable, h.bdd⟩

theorem BM.scale {f : ℝ → ℝ} (h : BM f) (c : ℝ) : BM fun y => c * f y := (BM.const c).mul h

theorem conv_add_bm {f g g' : ℝ → ℝ} (hf : Integrable f) (hg : BM g) (hg' : BM g') (x : ℝ) :
    conv f (fun y => g y + g' y) x = conv f g x + conv f g' x := by
  have i := int_refl hf x
  unfold conv
  rw [← integral_add (mul_bdd_int i hg) (mul_bdd_int i hg')]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

theorem bm_ite {f : ℝ → ℝ} (hf : BM f) (p : Prop) [Decidable p] : BM fun y => if p then f y else 0 := by
  by_cases h : p
  · simp only [ite_eq_left h]; exact hf
  · simp only [ite_eq_right h]; exact BM.const 0

/-- The summands of (7.6) by rows: σ_j B_ij * R_j, and in the terminal row also
σ_- B_{i,-} * R_- = σ_+ B_{i,+} * R_-. -/
def termL (α : ℝ) (N : ℕ∞) (b z : ℝ) (i : ℕ) (x : ℝ) : ℕ → ℝ :=
  spc N (fun l => (row α l).σ * conv (BR α l i) (RU N α b z l) x)
    (fun l => (row α l).σ * conv (BR α l i) (RV α b z l) x)

section PrefixL
variable (hL : IsLen α N) {i : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N)
include hL hi hi2

theorem termL_eq (b z : ℝ) {j : ℕ} (hj : ((j+1:ℕ):ℕ∞) ≤ N) (x : ℝ) : termL α N b z i x j =
    (row α (j+1)).σ * conv (BR α (j+1) i) (fun y => RU N α b z (j+1) y +
      if ((j+1:ℕ):ℕ∞) = N then RV α b z (j+1) y else 0) x := by
  have cB := ci_BR hL (show 1 ≤ j+1 by omega) hj hi hi2
  rw [conv_add_bm cB.int (bm_RU N α b z (j+1)) (bm_ite (bm_RV α b z (j+1)) _)]
  unfold termL spc
  rw [ite_eq_left hj, mul_add]
  congr 1
  by_cases h : ((j+1:ℕ):ℕ∞) = N
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]; unfold conv; simp

theorem prefix_L (b z : ℝ) {t : ℕ} (ht : ((t+1:ℕ):ℕ∞) ≤ N) (hit : i ≤ t ∨ ((t+1:ℕ):ℕ∞) = N) (x : ℝ) :
    ∑ j ∈ Finset.range (t+1), termL α N b z i x j =
      ellU N α b z i x + z * (row α i).u - ampl α b * (U i).a α x -
        if ((t+1:ℕ):ℕ∞) < N then
          bdy α (fun j y => (row α j).σ * BR α j i (x - y)) (yE α b z) (t+1+1) else 0 := by
  have h1 := green_L hL hi hi2 (yE α b z) ht hit x
  have bs : BM (sP α) := (den_sP hL.pos).ci.bm
  have h2 : ∀ j ∈ Finset.range (t+1), termL α N b z i x j =
      (row α (j+1)).σ * conv (BR α (j+1) i) (fun y => yE α b z (j+1) y -
        KP α N (fun l => yE α b z l) (j+1) y) x -
        if j = 0 then ampl α b * conv (BR α 1 i) (sP α) x else 0 := by
    intro j hj
    have hj' : ((j+1:ℕ):ℕ∞) ≤ N :=
      le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)) ht
    have cB := ci_BR hL (show 1 ≤ j+1 by omega) hj' hi hi2
    have b1 : BM fun y => RU N α b z (j+1) y + if ((j+1:ℕ):ℕ∞) = N then RV α b z (j+1) y else 0 :=
      (bm_RU N α b z (j+1)).add (bm_ite (bm_RV α b z (j+1)) _)
    have b2 : BM fun y => if j + 1 = 1 then ampl α b * sP α y else 0 := bm_ite (BM.scale bs _) _
    rw [termL_eq hL hi hi2 b z hj', funext fun y => yE_res hL b z (show 1 ≤ j+1 by omega) hj' y,
      conv_add_bm cB.int b1 b2]
    rcases Nat.eq_zero_or_pos j with rfl | h4
    · have e : conv (BR α (0+1) i) (fun y => if 0 + 1 = 1 then ampl α b * sP α y else 0) x =
          ampl α b * conv (BR α 1 i) (sP α) x := conv_mul_left _ _ _ _
      have h6 : (row α (0+1)).σ = 1 := rfl
      rw [e, h6, ite_eq_left rfl]; ring
    · have e : conv (BR α (j+1) i) (fun y => if j + 1 = 1 then ampl α b * sP α y else 0) x = 0 := by
        simp only [ite_eq_right (show ¬ j + 1 = 1 by omega)]
        unfold conv; simp
      rw [e, ite_eq_right h4.ne']; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, h1,
    Finset.sum_ite_eq' (Finset.range (t+1)) 0, ite_eq_left (Finset.mem_range.2 (Nat.succ_pos t)),
    conv_comm, B_first hL hi hi2, KP_yE_ell hL b z hi hi2]
  by_cases h5 : i = 1
  · rw [ite_eq_left h5, ite_eq_left h5]; ring
  · rw [ite_eq_right h5, ite_eq_right h5]; ring

end PrefixL

/-! ### Summability of A_j ‖R_j‖_∞ -/

/-- χ_D/D is nondecreasing. -/
theorem chi_linear (z : ℝ) (u v : ℕ) : ((u+v:ℕ):ℝ) * chi z v ≤ v * chi z (u+v) := by
  refine mul_le_mul_of_convex (D := fun n => chi z n) (chi_zero z).le (fun n => ?_)
    (Nat.le_add_left v u)
  have h1 := chi_rec z n
  have h2 : 0 ≤ chi z (n+1) := (chi_pos z (by omega)).le
  have h3 := Real.one_le_cosh (z/2)
  change 2 * chi z (n+1) ≤ chi z n + chi z (n+2)
  rw [h1]; nlinarith

/-- v²/(u(u+2v)). -/
def rat (u v : ℕ) : ℝ := (v:ℝ)^2 / (u * (u + 2*v))

theorem exp_neg_refL (z : ℝ) {r : Step} (hu : 1 ≤ r.u) (hv : 1 ≤ r.v) :
    Real.exp (-r.refL z) ≤ rat r.u r.v := by
  have hv0 : (0:ℝ) < r.v := by exact_mod_cast hv
  have hu0 : (0:ℝ) < r.u := by exact_mod_cast hu
  have h1 := Step.chi_v_pos z hv
  have h2 := Step.chi_t_pos z (r := r) hv
  have h3 := chi_pos z hu
  have h4 := chi_linear z r.u r.v
  have h5 := chi_sq_sub z r.u r.v
  have h6 := Step.chi_s_pos z (r := r) hv
  rw [Real.exp_neg, Step.refL, Real.exp_log (by positivity), inv_div]
  unfold rat
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← h5]
  have h7 : (((r.u + r.v : ℕ):ℝ) * chi z r.v)^2 ≤ (r.v * chi z (r.u + r.v))^2 :=
    pow_le_pow_left₀ (by positivity) h4 2
  push_cast at h7
  nlinarith

theorem soft_le_exp (t : ℝ) : soft t ≤ Real.exp t := by
  unfold soft
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp t by positivity)
  linarith

/-- R_j ≤ e^D v²/(u(u+2v)) in an ordinary row, D = sup_j ‖l_j - l_j⁰‖_∞. -/
theorem RU_le (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < N) (x : ℝ) :
    RU N α b z j x ≤ Real.exp (4 * π * Real.sin (π * α) * |b| * bdC α) *
      rat (row α j).u (row α j).v := by
  have hd := (hL.d_pos j h1 h2).ne'
  have h3 := (abs_le.1 (lE_bd hL.pos hL.le_half b z j x)).1
  have e0 : lP0 α z j = (row α j).refL z := ite_eq_right hd
  have h4 := exp_neg_refL z (u_pos α j h1) (v_pos α j)
  unfold RU ellU
  rw [ite_eq_right h2.ne, sub_zero]
  refine (soft_le_exp _).trans ?_
  calc Real.exp (-lE α b z j x) ≤ Real.exp (4 * π * Real.sin (π * α) * |b| * bdC α +
        -(row α j).refL z) := Real.exp_le_exp.2 (by rw [← e0]; linarith)
    _ = Real.exp (4 * π * Real.sin (π * α) * |b| * bdC α) * Real.exp (-(row α j).refL z) :=
        Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

/-- The telescoping majorant: with ψ = 1/u + 1/v + 1/(u+v) one has
A_j v_j²/(u_j(u_j+2v_j)) ≤ (ψ_j - ψ_{j+1})/2. -/
theorem summable_A_rat (hL : IsLen α ⊤) :
    Summable fun j => (row α (j+1)).A * rat (row α (j+1)).u (row α (j+1)).v := by
  set ψ : ℕ → ℝ := fun j => ((row α j).u : ℝ)⁻¹ + ((row α j).v : ℝ)⁻¹ +
    (((row α j).u : ℝ) + (row α j).v)⁻¹ with hψ
  have hA0 : ∀ j, 0 ≤ (row α (j+1)).A := fun j => by
    have hI := (hL.adm (show 1 ≤ j+1 by omega) le_top).inv (j+1) le_rfl
    exact hI.c_pos.le.trans hI.c_le
  have hr0 : ∀ j, 0 ≤ rat (row α (j+1)).u (row α (j+1)).v := fun j => by unfold rat; positivity
  have step : ∀ j, (row α (j+1)).A * rat (row α (j+1)).u (row α (j+1)).v ≤
      (ψ (j+1) - ψ (j+1+1)) / 2 := by
    intro j
    have hu : (0:ℝ) < (row α (j+1)).u := by exact_mod_cast u_pos α (j+1) (by omega)
    have hv : (0:ℝ) < (row α (j+1)).v := by exact_mod_cast v_pos α (j+1)
    have e1 := lengths_step hL.le_half (fun n => ((n:ℝ))⁻¹) (j+1)
    have e2 := lengths_step hL.le_half (fun n => (n:ℝ)) (j+1)
    have h1 := (A_le_inv hL (show 1 ≤ j+1 by omega) le_top).1
    have e3 : ψ (j+1) - ψ (j+1+1) = ((row α (j+1)).u : ℝ)⁻¹ -
        (((row α (j+1)).u : ℝ) + 2 * (row α (j+1)).v)⁻¹ := by
      simp only [hψ]
      push_cast at e1 e2
      rw [e1, e2, show ((row α (j+1)).v : ℝ) + ((row α (j+1)).u + (row α (j+1)).v) =
        (row α (j+1)).u + 2 * (row α (j+1)).v by ring]
      ring
    rw [e3]
    refine (mul_le_mul_of_nonneg_right h1 (hr0 j)).trans (le_of_eq ?_)
    unfold rat
    generalize ((row α (j+1)).u : ℝ) = p at hu
    generalize ((row α (j+1)).v : ℝ) = q at hv
    have : 0 < p + 2*q := by positivity
    field_simp
    ring
  refine summable_of_sum_range_le (c := ψ 1 / 2) (fun j => mul_nonneg (hA0 j) (hr0 j)) fun n => ?_
  have h2 : ∀ n, ∑ j ∈ Finset.range n, (row α (j+1)).A * rat (row α (j+1)).u (row α (j+1)).v ≤
      (ψ 1 - ψ (n+1)) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [step n]
  have h3 : 0 ≤ ψ (n+1) := by simp only [hψ]; positivity
  linarith [h2 n]

/-! ### The equation (7.6) -/

theorem conv_sup_le' {f g : ℝ → ℝ} {M : ℝ} (hf : Integrable f) (hg : ∀ x, |g x| ≤ M) (x : ℝ) :
    |conv f g x| ≤ (∫ y, |f y|) * M := by
  rw [conv_comm, mul_comm]; exact conv_sup_le hg hf x

/-- Absolute convergence in L^∞ of the sum in (7.6), for a fixed row i. -/
theorem summable_L (hL : IsLen α ⊤) (b z : ℝ) {i : ℕ} (hi : 1 ≤ i) : ∃ M : ℕ → ℝ, Summable M ∧
    ∀ j x, |(row α (j+1)).σ * conv (BR α (j+1) i) (RU ⊤ α b z (j+1)) x| ≤ M j := by
  obtain ⟨K, hK0, hK⟩ := BR_norms hL hi
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (4 * π * Real.sin (π * α) * |b| * bdC α) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have cB : ∀ j, CI (BR α (j+1) i) := fun j => ci_BR hL (show 1 ≤ j+1 by omega) le_top hi le_top
  have hR : ∀ j x, |RU ⊤ α b z (j+1) x| ≤ E * rat (row α (j+1)).u (row α (j+1)).v := fun j x => by
    have h1 := RU_le hL b z (show 1 ≤ j+1 by omega) (ENat.natCast_lt_top _) x
    rw [abs_of_nonneg (show 0 ≤ RU ⊤ α b z (j+1) x from (soft_pos _).le), hE]
    exact h1
  have hσ : ∀ j, |(row α j).σ| = 1 := fun j => by
    rcases sg_cases α j with h | h <;> rw [h] <;> norm_num
  refine ⟨fun j => (∫ y, |BR α (j+1) i y|) * (E * rat (row α (j+1)).u (row α (j+1)).v), ?_,
    fun j x => ?_⟩
  · refine summable_tail (summable_A_rat hL) (C := K * π * E) (i := i) fun j hj => ?_
    have h3 : 0 ≤ E * rat (row α (j+1)).u (row α (j+1)).v := (abs_nonneg _).trans (hR j 0)
    rw [abs_of_nonneg (mul_nonneg (integral_nonneg fun x => abs_nonneg _) h3)]
    refine (mul_le_mul_of_nonneg_right (hK (j+1) (by omega) le_top).2 h3).trans (le_of_eq ?_)
    ring
  · rw [abs_mul, hσ, one_mul]
    exact conv_sup_le' (cB j).int (hR j) x

/-- (7.6) for the ordinary and + species, at every point: the sum over all species converges to
ℓ_i + z u_i - 4πb sin(πα) a_i.  For an infinite table z ≤ 0 is used. -/
theorem hasSum_L (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) {i : ℕ} (hi : 1 ≤ i)
    (hi2 : (i:ℕ∞) ≤ N) (x : ℝ) : HasSum (termL α N b z i x)
      (ellU N α b z i x + z * (row α i).u - ampl α b * (U i).a α x) := by
  induction N using ENat.recTopCoe with
  | top =>
    have h2 : termL α ⊤ b z i x = fun j => (row α (j+1)).σ *
        conv (BR α (j+1) i) (RU ⊤ α b z (j+1)) x := by unfold termL; rw [spc_top]
    obtain ⟨M, hM, hM'⟩ := summable_L hL b z hi
    have hs : Summable (termL α ⊤ b z i x) := by
      rw [h2]; exact Summable.of_norm_bounded hM fun j => hM' j x
    obtain ⟨K, hK0, hK⟩ := BR_norms hL hi
    haveI := hL.isInf.swf_neBot hL.pos hL.le_half
    have hσ : ∀ j, |(row α j).σ| = 1 := fun j => by
      rcases sg_cases α j with h | h <;> rw [h] <;> norm_num
    have h4 := bdy_yE_tendsto hL b hz (ψ := fun j y => (row α j).σ * BR α j i (x - y))
      (fun j hj => (int_refl (ci_BR hL hj le_top hi le_top).int x).const_mul _)
      (K := K * π) (by positivity) (i := i) fun j hj => by
        have e : ∫ y, |(row α j).σ * BR α j i (x - y)| = ∫ y, |BR α j i y| := by
          rw [← integral_sub_left_eq_self (fun y => |BR α j i y|) volume x]
          exact integral_congr_ae (Eventually.of_forall fun y => by
            simp only [abs_mul, hσ, one_mul])
        rw [e]
        exact ((hK j hj le_top).2).trans (le_of_eq (by ring))
    have h3 : Tendsto (fun t => ∑ j ∈ Finset.range t, termL α ⊤ b z i x j) (swf α)
        (𝓝 (ellU ⊤ α b z i x + z * (row α i).u - ampl α b * (U i).a α x)) := by
      have h5 := h4.const_sub (ellU ⊤ α b z i x + z * (row α i).u - ampl α b * (U i).a α x)
      rw [sub_zero] at h5
      refine h5.congr' ?_
      filter_upwards [swf_ge (i+1)] with t ht
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [prefix_L hL hi le_top b z le_top (Or.inl (by omega)) x,
        ite_eq_left (ENat.natCast_lt_top _)]
    have h6 := hs.hasSum.tendsto_sum_nat.mono_left (swf_le (α := α))
    rw [← tendsto_nhds_unique h6 h3]
    exact hs.hasSum
  | coe J =>
    obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := (hL.last J rfl).1; omega⟩
    have h1 := prefix_L hL hi hi2 b z (t := t) le_rfl (Or.inr rfl) x
    rw [ite_eq_right (lt_irrefl _), sub_zero] at h1
    rw [← h1]
    refine hasSum_sum_of_ne_finset_zero fun j hj => spc_gt ?_
    have : t + 1 ≤ j := by simpa using hj
    exact_mod_cast Nat.lt_succ_of_le this

/-! ### The pressure (7.7) -/

theorem integral_KK {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : ∫ x, KK c x = c := by
  have h := fourier_KK h0 h1 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Sh, ite_true] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- The summands of (7.7) by rows: σ_j ∫ a_j R_j = ∫ K_{A_j} R_j. -/
def termP (α : ℝ) (N : ℕ∞) (b z : ℝ) : ℕ → ℝ :=
  spc N (fun l => ∫ x, KK (row α l).A x * RU N α b z l x)
    (fun l => ∫ x, KK (row α l).A x * RV α b z l x)

theorem row_KK (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    0 < (row α j).A ∧ (row α j).A < 1 :=
  have hI := (hL.adm h1 h2).inv j le_rfl
  ⟨hI.c_pos.trans_le hI.c_le, hL.A_lt h1 h2⟩

/-- 𝒦ᵀ(K_A) = K_A - e₁ s_α. -/
theorem KPt_KK (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    KPt α N (fun i y => KK (row α i).A y) j x = KK (row α j).A x - if j = 1 then sP α x else 0 := by
  have h3 := gK_eq hL h1 h2 x
  have e : KP α N (fun i y => (row α i).σ * KK (row α i).A y) j x =
      KP α N (fun i y => gK α i y) j x :=
    KP_congr (fun i a b y => by
      rw [gK_apply, Kd_of (row_KK hL a b).1 (row_KK hL a b).2]) h1 h2 x
  unfold KPt
  rw [e, h3, gK_apply, Kd_of (row_KK hL h1 h2).1 (row_KK hL h1 h2).2, mul_sub, ← mul_assoc,
    sg_sq, one_mul]
  by_cases h5 : j = 1
  · subst h5
    have h6 : (row α 1).σ = 1 := rfl
    rw [ite_eq_left rfl, h6, one_mul]
  · rw [ite_eq_right h5, mul_zero]

theorem prefix_P (hL : IsLen α N) (b z : ℝ) {t : ℕ} (ht : ((t+1:ℕ):ℕ∞) ≤ N) :
    ∑ j ∈ Finset.range (t+1), termP α N b z j = Pr α b z + z / 2 -
      if ((t+1:ℕ):ℕ∞) < N then bdy α (fun j y => KK (row α j).A y) (yE α b z) (t+1+1) else 0 := by
  have hH : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable fun y => KK (row α j).A y := fun j a b =>
    KK_integrable (row_KK hL a b).1 (row_KK hL a b).2
  have h1 := green hL hH (yE α b z) t ht
  have bs : BM (sP α) := (den_sP hL.pos).ci.bm
  have is : Integrable (sP α) := (den_sP hL.pos).int
  have bc : ∀ φ : ℝ →ᵇ ℝ, BM φ := fun φ =>
    ⟨(map_continuous φ).measurable, ‖φ‖, φ.norm_coe_le_norm⟩
  have h2 : ∀ j ∈ Finset.range (t+1), termP α N b z j =
      ((∫ x, KPt α N (fun j y => KK (row α j).A y) (j+1) x * yE α b z (j+1) x) -
        ∫ x, KK (row α (j+1)).A x * KP α N (fun l => yE α b z l) (j+1) x) +
      if j = 0 then (∫ x, sP α x * yE α b z 1 x) - ampl α b * ∫ x, sP α x * KK (1-α) x else 0 := by
    intro j hj
    have hj' : ((j+1:ℕ):ℕ∞) ≤ N :=
      le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)) ht
    have iH := hH (j+1) (by omega) hj'
    have bK : BM (KP α N (fun l => yE α b z l) (j+1)) := by
      have : KP α N (fun l => yE α b z l) (j+1) = KB α N (yE α b z) (j+1) :=
        funext fun y => KP_KB hL (show 1 ≤ j+1 by omega) hj' (yE α b z) y
      rw [this]; exact bc _
    have a1 := mul_bdd_int iH (bc (yE α b z (j+1)))
    have a2 := mul_bdd_int iH bK
    have a3 := mul_bdd_int iH (bm_RU N α b z (j+1))
    have a4 := mul_bdd_int iH (bm_ite (bm_RV α b z (j+1)) (((j+1:ℕ):ℕ∞) = N))
    have e1 : termP α N b z j = ∫ x, KK (row α (j+1)).A x * (RU N α b z (j+1) x +
        if ((j+1:ℕ):ℕ∞) = N then RV α b z (j+1) x else 0) := by
      have : ∫ x, KK (row α (j+1)).A x * (RU N α b z (j+1) x +
          if ((j+1:ℕ):ℕ∞) = N then RV α b z (j+1) x else 0) =
          (∫ x, KK (row α (j+1)).A x * RU N α b z (j+1) x) +
            ∫ x, KK (row α (j+1)).A x * if ((j+1:ℕ):ℕ∞) = N then RV α b z (j+1) x else 0 := by
        rw [← integral_add a3 a4]
        exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
      rw [this]
      unfold termP spc
      rw [ite_eq_left hj']
      congr 1
      by_cases h : ((j+1:ℕ):ℕ∞) = N
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, mul_zero, integral_zero]
    have e2 : ∀ x, RU N α b z (j+1) x + (if ((j+1:ℕ):ℕ∞) = N then RV α b z (j+1) x else 0) =
        yE α b z (j+1) x - KP α N (fun l => yE α b z l) (j+1) x -
          if j + 1 = 1 then ampl α b * sP α x else 0 := fun x => by
      rw [yE_res hL b z (show 1 ≤ j+1 by omega) hj' x]; ring
    rw [e1]
    simp only [e2, KPt_KK hL (show 1 ≤ j+1 by omega) hj']
    rcases Nat.eq_zero_or_pos j with rfl | h4
    · have hA1 : (row α (0+1)).A = 1 - α := rfl
      simp only [zero_add, ite_true] at a1 a2 iH ⊢
      have hA1' : (row α 1).A = 1 - α := rfl
      rw [hA1'] at a1 a2 iH ⊢
      have a5 := mul_bdd_int iH bs
      have a6 := mul_bdd_int is (bc (yE α b z 1))
      have f1 : ∫ x, KK (1-α) x * (yE α b z 1 x - KP α N (fun l => yE α b z l) 1 x - ampl α b * sP α x) =
          (∫ x, KK (1-α) x * yE α b z 1 x) - (∫ x, KK (1-α) x * KP α N (fun l => yE α b z l) 1 x) -
            ampl α b * ∫ x, KK (1-α) x * sP α x := by
        rw [← integral_const_mul]
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
          ((integral_sub (a1.sub a2) (a5.const_mul (ampl α b))).trans
            (congrArg (· - ∫ x, ampl α b * (KK (1-α) x * sP α x)) (integral_sub a1 a2)))
        simp only [Pi.sub_apply]; ring
      have f2 : ∫ x, (KK (1-α) x - sP α x) * yE α b z 1 x =
          (∫ x, KK (1-α) x * yE α b z 1 x) - ∫ x, sP α x * yE α b z 1 x := by
        rw [← integral_sub a1 a6]
        exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
      have f3 : ∫ x, KK (1-α) x * sP α x = ∫ x, sP α x * KK (1-α) x :=
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
      rw [f1, f2, f3]; ring
    · simp only [ite_eq_right (show ¬ j + 1 = 1 by omega), ite_eq_right h4.ne', sub_zero, add_zero]
      rw [← integral_sub a1 a2]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, h1,
    Finset.sum_ite_eq' (Finset.range (t+1)) 0, ite_eq_left (Finset.mem_range.2 (Nat.succ_pos t))]
  have g1 : ∫ x, sP α x * yE α b z 1 x = conv (sP α) (hE α b z 1) 0 + z / 2 := by
    have i1 := mul_bdd_int is (bc (hE α b z 1))
    rw [conv_zero]
    have : ∫ x, sP α x * yE α b z 1 x = (∫ x, sP α x * hE α b z 1 x) + z * ∫ x, sP α x := by
      rw [← integral_const_mul, ← integral_add i1 (is.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have : ((row α 1).u : ℝ) = 1 := by
        change (((1:ℕ)):ℝ) = 1; norm_num
      simp only [yE_apply, this]; ring
    rw [this, integral_sP hL.pos]; ring
  have g2 : ampl α b * ∫ x, sP α x * KK (1-α) x = b * eStar α := by
    unfold eStar ampl; rw [conv_zero]; ring
  rw [g1, g2, Pr_eq]; ring

/-- (7.7): P = -z/2 + Σ_j σ_j ∫ a_j R_j over all species. -/
theorem hasSum_P (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    HasSum (termP α N b z) (Pr α b z + z / 2) := by
  induction N using ENat.recTopCoe with
  | top =>
    haveI := hL.isInf.swf_neBot hL.pos hL.le_half
    refine hasSum_of_filter (fun j => ?_) (swf_le (α := α)) ?_
    · refine spc_nonneg (fun j h1 h2 => integral_nonneg fun x => mul_nonneg
        (KK_pos (row_KK hL h1 h2).1 (row_KK hL h1 h2).2 x).le (soft_pos _).le)
        (fun j h1 h2 => absurd h2 (ENat.natCast_ne_top j)) j
    · have h4 := bdy_yE_tendsto hL b hz (ψ := fun j y => KK (row α j).A y)
        (fun j hj => KK_integrable (row_KK hL hj le_top).1 (row_KK hL hj le_top).2)
        (K := 1) zero_le_one (i := 0) fun j hj => by
          have hA := row_KK hL (show 1 ≤ j by omega) le_top
          have e : ∫ y, |KK (row α j).A y| = ∫ y, KK (row α j).A y :=
            integral_congr_ae (Eventually.of_forall fun y => abs_of_nonneg (KK_pos hA.1 hA.2 y).le)
          rw [e, integral_KK hA.1 hA.2, one_mul]
      have h5 := h4.const_sub (Pr α b z + z / 2)
      rw [sub_zero] at h5
      refine h5.congr' ?_
      filter_upwards [swf_ge 1] with t ht
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [prefix_P hL b z le_top, ite_eq_left (ENat.natCast_lt_top _)]
  | coe J =>
    obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := (hL.last J rfl).1; omega⟩
    have h1 := prefix_P hL b z (t := t) le_rfl
    rw [ite_eq_right (lt_irrefl _), sub_zero] at h1
    rw [← h1]
    refine hasSum_sum_of_ne_finset_zero fun j hj => spc_gt ?_
    have : t + 1 ≤ j := by simpa using hj
    exact_mod_cast Nat.lt_succ_of_le this

#print axioms hE_split
#print axioms yE_res
#print axioms bdy_yE_tendsto
#print axioms summable_A_rat
#print axioms hasSum_L
#print axioms hasSum_P
end XXZ.AnnalsGibbs.TBA.Plane
end
