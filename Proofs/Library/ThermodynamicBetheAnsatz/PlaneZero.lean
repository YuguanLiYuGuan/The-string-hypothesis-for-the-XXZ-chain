import AnnalsGibbs.ClaudeTBAPlaneTail

/-!
Infinite tables: uniqueness of the nonlinear equation among all measurable functions with bounded
deviations, evenness in z, mass 1/2 at z = 0, convergence of ν, e and P along approximations of an
irrational angle, and P_z = ν - 1/2 for all z ≤ 0.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {N : ℕ∞}

/-! ### Uniqueness of the nonlinear equation -/

theorem Inf.nl_unique_cb (hL : IsLen α ⊤) {c z C : ℝ} {L L' : ℕ → ℝ →ᵇ ℝ}
    (h : ∀ j : ℕ, 1 ≤ j → ∀ x, L j x = (if j = 1 then c * sP α x else 0) +
      KP α ⊤ (fun i y => hP α z i (L i y)) j x)
    (h' : ∀ j : ℕ, 1 ≤ j → ∀ x, L' j x = (if j = 1 then c * sP α x else 0) +
      KP α ⊤ (fun i y => hP α z i (L' i y)) j x)
    (hb : ∀ j : ℕ, 1 ≤ j → ∀ x, |L j x - lP0 α z j| ≤ C)
    (hb' : ∀ j : ℕ, 1 ≤ j → ∀ x, |L' j x - lP0 α z j| ≤ C) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    L j x = L' j x := by
  have key : ∀ {L : ℕ → ℝ →ᵇ ℝ}, (∀ j : ℕ, 1 ≤ j → ∀ x, L j x = (if j = 1 then c * sP α x else 0) +
      KP α ⊤ (fun i y => hP α z i (L i y)) j x) → ∀ j : ℕ, 1 ≤ j →
        L j - const ℝ (lP0 α z j) = KB α ⊤ (devB α z L) j + inB hL.pos c j := by
    intro L h j hj
    refine BoundedContinuousFunction.ext fun x => ?_
    have e1 : KP α ⊤ (fun i y => hP α z i (L i y)) j x =
        KP α ⊤ (fun i y => (const ℝ ((row α i).refH z) + devB α z L i) y) j x :=
      KP_congr (h := fun i y => hP α z i (L i y))
        (h' := fun i y => (const ℝ ((row α i).refH z) + devB α z L i) y) (fun i h3 _ y => by
          rw [hP_eq α z h3, add_apply, const_apply, devB_apply z L h3]) hj le_top x
    have e2 : KP α ⊤ (fun i y => hP α z i (L i y)) j x = lP0 α z j + KB α ⊤ (devB α z L) j x := by
      rw [e1, KP_KB hL hj le_top, KB_add, KB_const hL z hj le_top, add_apply, const_apply]
    change L j x - lP0 α z j = KB α ⊤ (devB α z L) j x + inB hL.pos c j x
    rw [h j hj x, e2, inB_apply]; ring
  have bd : ∀ {L : ℕ → ℝ →ᵇ ℝ}, (∀ j : ℕ, 1 ≤ j → ∀ x, |L j x - lP0 α z j| ≤ C) →
      ∀ j : ℕ, 1 ≤ j → ‖devB α z L j‖ ≤ 2 * C := by
    intro L hb j hj
    have hC : 0 ≤ C := (abs_nonneg _).trans (hb j hj 0)
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
    rw [devB_apply z L hj]
    exact (abs_phi_le (wt_wt α j z) _).trans (mul_le_mul_of_nonneg_left (hb j hj x) zero_le_two)
  have hu := fun i => hL.isInf.nl_unique hL.pos hL.le_half (z := z) (B := 2*C)
    (w := fun j => L j - const ℝ (lP0 α z j)) (w' := fun j => L' j - const ℝ (lP0 α z j))
    (p := inB hL.pos c) (devB_zero z L) (devB_zero z L') (fun i hi x => devB_apply z L hi x)
    (fun i hi x => devB_apply z L' hi x) (key h) (key h') (bd hb) (bd hb') i
  have e := key h j hj
  have e' := key h' j hj
  have h1 : KB α ⊤ (devB α z L) j = KB α ⊤ (devB α z L') j := KB_congr (fun i _ _ => hu i) hj le_top
  rw [h1, ← e'] at e
  have h2 := DFunLike.congr_fun e x
  change L j x - lP0 α z j = L' j x - lP0 α z j at h2
  linarith

theorem lE_nl (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    lE α b z j x = (if j = 1 then ampl α b * sP α x else 0) +
      KP α N (fun i y => hP α z i (lE α b z i y)) j x := by
  have hN := hL.eq_len
  have h3 := (planeSol hL.pos hL.le_half b z).nl j h1 (hN ▸ h2) x
  rw [← hN] at h3
  exact h3

theorem lE_bd (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) (j : ℕ) (x : ℝ) :
    |lE α b z j x - lP0 α z j| ≤ 4 * π * Real.sin (π * α) * |b| * bdC α := by
  rw [lE_apply, add_sub_cancel_left]
  exact ((dev α b z j).abs_le_norm x).trans (dev_norm h0 h b z j)

/-- Uniqueness almost everywhere for an infinite table among all measurable solutions with
sup_j ‖l_j - l_j⁰‖_∞ < ∞. -/
theorem unique_nl_inf (hL : IsLen α ⊤) {b z C : ℝ} {l : ℕ → ℝ → ℝ}
    (hm : ∀ j : ℕ, 1 ≤ j → AEStronglyMeasurable (l j) volume)
    (hb : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x, |l j x - lP0 α z j| ≤ C)
    (h : ∀ j : ℕ, 1 ≤ j → ∀ᵐ x, l j x =
      (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) +
        KP α ⊤ (fun i y => hP α z i (l i y)) j x) {j : ℕ} (hj : 1 ≤ j) :
    l j =ᵐ[volume] lE α b z j := by
  have hLL : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ ⊤ → LL fun x => l j x - lP0 α z j := fun j h1 _ =>
    ⟨(hm j h1).sub aestronglyMeasurable_const, C, fun _ => 0, integrable_zero _ _ _,
      (hb j h1).mono fun x hx => by simpa using hx⟩
  choose L hLe using exists_L hL (ampl α b) z hLL
  have hl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ ⊤ → l j =ᵐ[volume] L j := fun j h1 h2 => by
    filter_upwards [h j h1] with x hx
    have e : ampl α b = 4 * π * b * Real.sin (π * α) := rfl
    rw [hx, hLe j h1 h2 x, e]
  have hLnl : ∀ j : ℕ, 1 ≤ j → ∀ x, L j x = (if j = 1 then ampl α b * sP α x else 0) +
      KP α ⊤ (fun i y => hP α z i (L i y)) j x := fun j h1 x => by
    rw [hLe j h1 le_top x, KP_hP_ae z (L := fun i => L i) hl h1 le_top x]
  have hLb : ∀ j : ℕ, 1 ≤ j → ∀ x, |L j x - lP0 α z j| ≤ C := fun j h1 => by
    have h2 : ∀ᵐ x, |L j x - lP0 α z j| ≤ C := by
      filter_upwards [hb j h1, hl j h1 le_top] with x a1 a2; rwa [← a2]
    have h3 : IsClosed {x | |L j x - lP0 α z j| ≤ C} :=
      isClosed_le (((map_continuous (L j)).sub continuous_const).abs) continuous_const
    have h4 : Dense {x | |L j x - lP0 α z j| ≤ C} := Measure.dense_of_ae h2
    intro x
    have := h3.closure_eq ▸ h4.closure_eq
    have h5 : x ∈ {x | |L j x - lP0 α z j| ≤ C} := by rw [this]; trivial
    exact h5
  filter_upwards [hl j hj le_top] with x hx
  rw [hx]
  refine Inf.nl_unique_cb hL (C := max C (4 * π * Real.sin (π * α) * |b| * bdC α)) hLnl
    (fun j h1 x => lE_nl hL b z h1 le_top x) (fun j h1 x => (hLb j h1 x).trans (le_max_left _ _))
    (fun j _ x => (lE_bd hL.pos hL.le_half b z j x).trans (le_max_right _ _)) hj x

/-! ### Evenness -/

theorem lP0_neg (α z : ℝ) (j : ℕ) : lP0 α (-z) j = lP0 α z j := by
  unfold lP0 Step.refE Step.refL
  simp only [chi_neg]

theorem hP_neg (α z : ℝ) (j : ℕ) (t : ℝ) : hP α (-z) j t = hP α z j t := by
  have : (row α j).gam (-z) = -(row α j).gam z := by unfold Step.gam; ring
  unfold hP
  rw [this, Real.cosh_neg]

/-- l_j is even in z. -/
theorem lE_neg (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    lE α b (-z) j x = lE α b z j x := by
  have h3 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ x, lE α b (-z) j x =
      (if j = 1 then ampl α b * sP α x else 0) +
        KP α N (fun i y => hP α z i (lE α b (-z) i y)) j x := fun j h1 h2 x => by
    have h4 := lE_nl hL b (-z) h1 h2 x
    simp only [hP_neg] at h4
    exact h4
  induction N using ENat.recTopCoe with
  | top =>
    refine Inf.nl_unique_cb hL (C := 4 * π * Real.sin (π * α) * |b| * bdC α)
      (fun j h1 x => h3 j h1 le_top x) (fun j h1 x => lE_nl hL b z h1 le_top x) (fun j h1 x => ?_)
      (fun j _ x => lE_bd hL.pos hL.le_half b z j x) h1 x
    rw [← lP0_neg]; exact lE_bd hL.pos hL.le_half b (-z) j x
  | coe J =>
    exact nl_unique hL.complete (fun j h1 h2 x => h3 j h1 (by exact_mod_cast h2) x)
      (fun j h1 h2 x => lE_nl hL b z h1 (by exact_mod_cast h2) x) h1 (by exact_mod_cast h2) x

theorem Pr_neg (hL : IsLen α N) (b z : ℝ) : Pr α b (-z) = Pr α b z := by
  have e : (fun x => hP α (-z) 1 (lP0 α (-z) 1 + (dev α b (-z) 1).fn x)) =
      fun x => hP α z 1 (lP0 α z 1 + (dev α b z 1).fn x) := funext fun x => by
    have h1 := lE_neg hL b z le_rfl hL.one_le x
    rw [lE_apply, lE_apply] at h1
    rw [hP_neg, h1]
  unfold Pr
  rw [e]

/-! ### The mass at z = 0 and for z ≤ 0 -/

theorem exp_add_bound (l w : ℝ) : 1 + Real.exp (l + w) ≤ Real.exp |w| * (1 + Real.exp l) := by
  have h1 : Real.exp w ≤ Real.exp |w| := Real.exp_le_exp.2 (le_abs_self w)
  have h2 : 1 ≤ Real.exp |w| := Real.one_le_exp (abs_nonneg w)
  rw [Real.exp_add]
  nlinarith [Real.exp_pos l]

/-- At z = 0 the fillings of the rows with u + v ≤ 3 v are bounded below. -/
theorem fill_ge (hL : IsLen α ⊤) (b : ℝ) {D : ℝ} {j : ℕ} (hD : ‖dev α b 0 j‖ ≤ D) (h1 : 1 ≤ j)
    (h3 : (row α j).u + (row α j).v ≤ 3 * (row α j).v) (x : ℝ) :
    1 ≤ 9 * Real.exp D * thE ⊤ α b 0 j x := by
  have hu := u_pos α j h1
  have hv := v_pos α j
  have hd0 : (row α j).d ≠ 0 := (hL.d_pos j h1 (ENat.natCast_lt_top j)).ne'
  have e0 : lP0 α 0 j = (row α j).refL 0 := ite_eq_right hd0
  have e1 : thE ⊤ α b 0 j x = (1 + Real.exp (lE α b 0 j x))⁻¹ := ite_eq_right (ENat.natCast_ne_top j)
  have h4 := exp_add_bound (lP0 α 0 j) ((dev α b 0 j).fn x)
  rw [e0, Step.one_add_exp_refL 0 hu hv, chi_zero_field, chi_zero_field] at h4
  have h5 : Real.exp |(dev α b 0 j).fn x| ≤ Real.exp D :=
    Real.exp_le_exp.2 (((dev α b 0 j).abs_le_norm x).trans hD)
  have hv' : (0:ℝ) < (row α j).v := by exact_mod_cast hv
  have h6 : ((((row α j).u + (row α j).v : ℕ):ℝ) / (row α j).v) ^ 2 ≤ 9 := by
    have h7 : (((row α j).u + (row α j).v : ℕ):ℝ) / (row α j).v ≤ 3 := by
      rw [div_le_iff₀ hv']; exact_mod_cast h3
    have h8 : 0 ≤ (((row α j).u + (row α j).v : ℕ):ℝ) / (row α j).v := by positivity
    nlinarith
  have hp : 0 < 1 + Real.exp (lE α b 0 j x) := by positivity
  have h9 : 1 + Real.exp (lE α b 0 j x) ≤ 9 * Real.exp D := by
    rw [lE_apply, e0]
    refine h4.trans ?_
    calc _ ≤ Real.exp D * 9 := mul_le_mul h5 h6 (by positivity) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  rw [e1, ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
  exact h9

/-- ∫H_{j-1} ≤ 2 ∫T_j. -/
theorem hole_mass_le (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    ∫ x, (hole α b z (j-1)).fn x ≤ 2 * ∫ x, (tot α b z j).fn x := by
  have h0 := hL.pos
  have h := hL.le_half
  have hN := hL.eq_len
  have hk := half_sP (hL.c_pos h1 h2)
  have h3 := hk.integral_conv (hole α b z (j-1)).integrable
  have h4 : ∫ x, conv (sP (row α j).c) (hole α b z (j-1)).fn x ≤ ∫ x, (tot α b z j).fn x := by
    refine integral_mono (hk.int_conv (hole α b z (j-1)).integrable) (tot α b z j).integrable
      fun x => ?_
    have h5 := totB_ge h0 h b z h1 (hN ▸ h2) x
    rw [conv_sP (hL.c_pos h1 h2), tot_fn h0 h]
    refine le_trans ?_ h5
    refine le_add_of_nonneg_left ?_
    split_ifs
    · exact (sP_pos h0 x).le
    · exact le_rfl
  linarith

/-- No mass escapes at z = 0: ν = 1/2. -/
theorem nuE_zero_inf (hL : IsLen α ⊤) (b : ℝ) : nuE ⊤ α b 0 = 1/2 := by
  have h0 := hL.pos
  have h := hL.le_half
  haveI := hL.isInf.swf_neBot h0 h
  set D := 4 * π * Real.sin (π * α) * |b| * bdC α with hDd
  have hD : ∀ j, ‖dev α b 0 j‖ ≤ D := dev_norm h0 h b 0
  have hs := (spE_summable hL b 0).tendsto_atTop_zero
  have h1 : Tendsto (fun t => 18 * Real.exp D * spE ⊤ α b 0 t + 18 * Real.exp D * spE ⊤ α b 0 (t+1))
      (swf α) (𝓝 0) := by
    have h2 := (hs.const_mul (18 * Real.exp D)).add
      ((hs.comp (tendsto_add_atTop_nat 1)).const_mul (18 * Real.exp D))
    rw [mul_zero, add_zero] at h2
    exact h2.mono_left swf_le
  have h2 := (eqComp hL b 0).switch_tendsto hL
  have hH : ∀ j, 1 ≤ j → holes ⊤ (TE α b 0) (rhoE ⊤ α b 0) (tauE ⊤ α b 0) j = (hole α b 0 j).fn :=
    fun j h1 => funext fun x => holes_eq hL b 0 h1 le_top x
  -- the masses at the next two rows
  have hT : ∀ j, 1 ≤ j → (row α j).u + (row α j).v ≤ 3 * (row α j).v →
      ∫ x, (tot α b 0 j).fn x ≤ 9 * Real.exp D * ∫ x, rhoE ⊤ α b 0 j x := by
    intro j h3 h4
    rw [← integral_const_mul]
    refine integral_mono (tot α b 0 j).integrable
      (((eqComp hL b 0).int_ρ j h3 le_top).const_mul _) fun x => ?_
    have h5 := mul_le_mul_of_nonneg_left (fill_ge hL b (hD j) h3 h4 x) (tot_nonneg h0 h b 0 j x)
    change (tot α b 0 j).fn x ≤ 9 * Real.exp D * ((tot α b 0 j).fn x * thE ⊤ α b 0 j x)
    linarith
  have hsp : ∀ j, spE ⊤ α b 0 j = (row α (j+1)).u * ∫ x, rhoE ⊤ α b 0 (j+1) x := fun j =>
    spc_lt (ENat.natCast_lt_top _)
  have h3 : Tendsto (fun t => ((row α t).v:ℝ) * (∫ x, holes ⊤ (TE α b 0) (rhoE ⊤ α b 0)
      (tauE ⊤ α b 0) t x) + (row α t).u * ∫ x, holes ⊤ (TE α b 0) (rhoE ⊤ α b 0) (tauE ⊤ α b 0)
        (t+1) x) (swf α) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [swf_ge 1] with t h4
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) ((eqComp hL b 0).H_mass_nonneg h4 le_top))
        (mul_nonneg (Nat.cast_nonneg _) ((eqComp hL b 0).H_mass_nonneg (by omega) le_top))
    · filter_upwards [swf_sw, swf_ge 1] with t hsw h4
      rw [hH t h4, hH (t+1) (by omega), hsp, hsp]
      have r1 : row α (t+1) = _ := (row_succ h t).trans (Step.next_sw _ hsw.2)
      have u1 : (row α (t+1)).u = (row α t).v := by rw [r1]
      have v1 : (row α (t+1)).v = (row α t).u + (row α t).v := by rw [r1]
      have r2 : (row α (t+1+1)).u + (row α (t+1+1)).v ≤ 3 * (row α (t+1+1)).v ∧
          (row α t).u ≤ (row α (t+1+1)).u := by
        rw [row_succ h (t+1)]
        by_cases hs2 : (row α (t+1)).d < (row α (t+1)).c
        · rw [Step.next_sw _ hs2]; simp only [u1, v1]; omega
        · rw [Step.next_not _ hs2]; simp only [u1, v1]; omega
      have m1 := hole_mass_le hL b 0 (show 1 ≤ t+1 by omega) le_top
      have m2 := hole_mass_le hL b 0 (show 1 ≤ t+1+1 by omega) le_top
      rw [Nat.add_sub_cancel] at m1 m2
      have m3 := hT (t+1) (by omega) (by rw [u1, v1]; omega)
      have m4 := hT (t+1+1) (by omega) r2.1
      have p1 : 0 ≤ ∫ x, rhoE ⊤ α b 0 (t+1+1) x := (eqComp hL b 0).ρ_nonneg (by omega) le_top
      have hE := Real.exp_pos D
      rw [u1]
      have hu2 : ((row α t).u:ℝ) ≤ (row α (t+1+1)).u := by exact_mod_cast r2.2
      have hv0 : (0:ℝ) ≤ (row α t).v := Nat.cast_nonneg _
      have hu0 : (0:ℝ) ≤ (row α t).u := Nat.cast_nonneg _
      refine add_le_add ?_ ?_
      · calc _ ≤ ((row α t).v:ℝ) * (2 * (9 * Real.exp D * ∫ x, rhoE ⊤ α b 0 (t+1) x)) :=
              mul_le_mul_of_nonneg_left (by linarith) hv0
          _ = _ := by ring
      · calc _ ≤ ((row α t).u:ℝ) * (2 * (9 * Real.exp D * ∫ x, rhoE ⊤ α b 0 (t+1+1) x)) :=
              mul_le_mul_of_nonneg_left (by linarith) hu0
          _ ≤ ((row α (t+1+1)).u:ℝ) * (2 * (9 * Real.exp D * ∫ x, rhoE ⊤ α b 0 (t+1+1) x)) :=
              mul_le_mul_of_nonneg_right hu2 (by positivity)
          _ = _ := by ring
  have h4 := tendsto_nhds_unique h2 h3
  change 1 - 2 * nuE ⊤ α b 0 = 0 at h4
  linarith

theorem th_sum_le {g t : ℝ} (hg : g ≤ 0) :
    (1 + Real.exp (t - g))⁻¹ + (1 + Real.exp (-t - g))⁻¹ ≤ 1 := by
  have h1 : 1 ≤ Real.exp (t - g) * Real.exp (-t - g) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  have p1 := Real.exp_pos (t - g)
  have p2 := Real.exp_pos (-t - g)
  generalize Real.exp (t - g) = a at *
  generalize Real.exp (-t - g) = c at *
  have e : (1 + a)⁻¹ + (1 + c)⁻¹ = (2 + a + c) / ((1 + a) * (1 + c)) := by field_simp; ring
  rw [e, div_le_one (by positivity)]
  nlinarith

/-- ν ≤ 1/2 for z ≤ 0. -/
theorem nuE_le (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) : nuE N α b z ≤ 1/2 := by
  induction N using ENat.recTopCoe with
  | top => exact (eqComp hL b z).nu_le hL
  | coe J =>
    have h1 := nuE_terminal hL b z
    have h2 : ∫ x, (tot α b z J).fn x * (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1) ≤ 0 := by
      refine integral_nonpos fun x => ?_
      have hg : (row α J).gam z ≤ 0 := by
        unfold Step.gam
        have : (0:ℝ) ≤ ((row α J).u + (row α J).v : ℕ) := Nat.cast_nonneg _
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (tot_nonneg hL.pos hL.le_half b z J x)
        (by have := th_sum_le (t := lE α b z J x) hg; unfold thp thm; linarith)
    have h3 : (0:ℝ) ≤ ((row α J).u + (row α J).v) / 2 := by positivity
    have := mul_nonpos_of_nonneg_of_nonpos h3 h2
    linarith

/-- ν = 1/2 at z = 0 for every table. -/
theorem nuE_zero (hL : IsLen α N) (b : ℝ) : nuE N α b 0 = 1/2 := by
  induction N using ENat.recTopCoe with
  | top => exact nuE_zero_inf hL b
  | coe J =>
    have h1 := nuE_terminal hL b 0
    have h2 : ∀ x, thp α 0 J (lE α b 0 J x) + thm α 0 J (lE α b 0 J x) - 1 = 0 := fun x => by
      have hg : (row α J).gam 0 = 0 := by unfold Step.gam; ring
      unfold thp thm
      rw [hg, sub_zero, sub_zero, Real.exp_neg]
      have := Real.exp_pos (lE α b 0 J x)
      field_simp
      ring
    simp only [h2, mul_zero, integral_zero] at h1
    linarith

#print axioms unique_nl_inf
#print axioms Pr_neg
#print axioms nuE_zero
end XXZ.AnnalsGibbs.TBA.Plane
end
