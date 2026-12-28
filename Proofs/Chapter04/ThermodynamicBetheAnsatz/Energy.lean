import AnnalsGibbs.ClaudeTBAKKer

/-!
Particle number and energy of competitors, (4.31)-(4.33) and (4.38), for finite and infinite
tables.  Sums run over all species: in a terminal row the second species has the triple
(v, c, -σ).  In an infinite table the boundary terms vanish along the interchanges.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {N : ℕ∞}

/-! ### Sums over species -/

/-- The contribution of row j+1 to a sum over species: f for the ordinary or + species, g for the
- species of a terminal row. -/
def spc (N : ℕ∞) (f g : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if ((j+1:ℕ):ℕ∞) ≤ N then f (j+1) else 0) + if ((j+1:ℕ):ℕ∞) = N then g (j+1) else 0

section Spc
variable {f g : ℕ → ℝ}

theorem spc_lt {j : ℕ} (h : ((j+1:ℕ):ℕ∞) < N) : spc N f g j = f (j+1) := by
  unfold spc; rw [ite_eq_left h.le, ite_eq_right h.ne, add_zero]

theorem spc_top : spc ⊤ f g = fun j => f (j+1) := funext fun j => spc_lt (ENat.natCast_lt_top _)

theorem spc_last (t : ℕ) : spc ((t+1:ℕ):ℕ∞) f g t = f (t+1) + g (t+1) := by
  unfold spc; rw [ite_eq_left le_rfl, ite_eq_left rfl]

theorem spc_gt {j : ℕ} (h : N < ((j+1:ℕ):ℕ∞)) : spc N f g j = 0 := by
  unfold spc; rw [ite_eq_right h.not_ge, ite_eq_right h.ne', add_zero]

theorem hasSum_spc (t : ℕ) (f g : ℕ → ℝ) : HasSum (spc ((t+1:ℕ):ℕ∞) f g)
    ((∑ j ∈ Finset.range (t+1), f (j+1)) + g (t+1)) := by
  have h0 : ∀ j, j ∉ Finset.range (t+1) → spc ((t+1:ℕ):ℕ∞) f g j = 0 := fun j hj => spc_gt (by
    have : t + 1 ≤ j := by simpa using hj
    exact_mod_cast Nat.lt_succ_of_le this)
  have h1 : HasSum (spc ((t+1:ℕ):ℕ∞) f g)
      (∑ j ∈ Finset.range (t+1), spc ((t+1:ℕ):ℕ∞) f g j) := hasSum_sum_of_ne_finset_zero h0
  have h2 : ∑ j ∈ Finset.range (t+1), spc ((t+1:ℕ):ℕ∞) f g j =
      (∑ j ∈ Finset.range (t+1), f (j+1)) + g (t+1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, spc_last, ← add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j hj => spc_lt (by
      exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.1 hj))
  rwa [h2] at h1

theorem spc_nonneg (hf : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → 0 ≤ f j)
    (hg : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) = N → 0 ≤ g j) (j : ℕ) : 0 ≤ spc N f g j := by
  unfold spc
  refine add_nonneg ?_ ?_
  · split_ifs with h
    · exact hf _ (by omega) h
    · exact le_rfl
  · split_ifs with h
    · exact hg _ (by omega) h
    · exact le_rfl

end Spc

/-! ### Interchanges -/

/-- The interchanges t → ∞ of an infinite table. -/
def swf (α : ℝ) : Filter ℕ := atTop ⊓ 𝓟 {t | (row α t).sw}

theorem swf_le : swf α ≤ atTop := inf_le_left

theorem swf_sw : ∀ᶠ t in swf α, (row α t).sw := mem_inf_of_right (mem_principal_self _)

theorem swf_ge (M : ℕ) : ∀ᶠ t in swf α, M ≤ t := swf_le (eventually_ge_atTop M)

theorem Inf.swf_neBot (hi : Inf α) (h0 : 0 < α) (h : α ≤ 1/2) : (swf α).NeBot := by
  refine inf_principal_neBot_iff.2 fun U hU => ?_
  obtain ⟨n, hn⟩ := mem_atTop_sets.1 hU
  obtain ⟨i, h1, h2⟩ := hi.exists_sw h0 h n
  exact ⟨i, hn i h1, h2⟩

theorem Inf.tendsto_u (hi : Inf α) (h0 : 0 < α) (h : α ≤ 1/2) :
    Tendsto (fun t => ((row α t).u : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun M => by
    obtain ⟨t₀, ht⟩ := hi.large h0 h M
    exact eventually_atTop.2 ⟨t₀, fun t h1 => (ht t h1).1⟩)

theorem Inf.tendsto_v (hi : Inf α) (h0 : 0 < α) (h : α ≤ 1/2) :
    Tendsto (fun t => ((row α t).v : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun M => by
    obtain ⟨t₀, ht⟩ := hi.large h0 h M
    exact eventually_atTop.2 ⟨t₀, fun t h1 => (ht t h1).2⟩)

theorem IsLen.isInf (hL : IsLen α ⊤) : Inf α := fun j h1 => hL.d_pos j h1 (ENat.natCast_lt_top j)

/-! ### Particle number -/

/-- ν' = Σ_j u_j ∫ρ_j. -/
def nuS (α : ℝ) (N : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : ℝ :=
  ∑' j, spc N (fun i => (row α i).u * ∫ x, ρ i x) (fun i => (row α i).v * ∫ x, τ x) j

/-- e' = 4π sin(πα) Σ_j σ_j ∫ K_{A_j} ρ_j. -/
def enS (α : ℝ) (N : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : ℝ :=
  4 * π * Real.sin (π * α) * ∑' j, spc N (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
    (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x) j

namespace Competitor
variable {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem ρ_nonneg (C : Competitor α N T ρ τ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    0 ≤ ∫ x, ρ j x := integral_nonneg_of_ae ((C.ρ_mem j h1 h2).mono fun _ hx => hx.1)

theorem τ_nonneg (C : Competitor α N T ρ τ) {j : ℕ} (h2 : (j:ℕ∞) = N) :
    0 ≤ ∫ x, τ x := integral_nonneg_of_ae ((C.τ_mem j h2).mono fun _ hx => hx.1)

theorem H_mass_nonneg (C : Competitor α N T ρ τ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    0 ≤ ∫ x, holes N T ρ τ j x := integral_nonneg_of_ae (C.H_nonneg h1 h2)

theorem nu_partial_le (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((row α (j+1)).u : ℝ) * ∫ x, ρ (j+1) x ≤ 1/2 := by
  obtain ⟨t, h1, h2⟩ := hL.isInf.exists_sw hL.pos hL.le_half (n+1)
  have h3 := C.switch_mass hL (by omega) h2
  have h4 : ∑ j ∈ Finset.range n, ((row α (j+1)).u : ℝ) * ∫ x, ρ (j+1) x ≤
      ∑ j ∈ Finset.range t, ((row α (j+1)).u : ℝ) * ∫ x, ρ (j+1) x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun j _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (C.ρ_nonneg (by omega) le_top)
  linarith [h3.1, h3.2.1]

/-- The particle numbers are summable. -/
theorem summable_nu (hL : IsLen α N) (C : Competitor α N T ρ τ) :
    Summable (spc N (fun i => (row α i).u * ∫ x, ρ i x) (fun i => (row α i).v * ∫ x, τ x)) := by
  induction N using ENat.recTopCoe with
  | top =>
    rw [spc_top]
    exact summable_of_sum_range_le (c := 1/2) (fun j => mul_nonneg (Nat.cast_nonneg _)
      (C.ρ_nonneg (by omega) le_top)) (C.nu_partial_le hL)
  | coe J =>
    obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := (hL.last J rfl).1; omega⟩
    exact (hasSum_spc t _ _).summable

theorem hasSum_nu (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) :
    HasSum (fun j => ((row α (j+1)).u : ℝ) * ∫ x, ρ (j+1) x) (nuS α ⊤ ρ τ) := by
  have := (C.summable_nu hL).hasSum
  unfold nuS
  rwa [spc_top] at this ⊢

/-- (4.38) in the limit: v_t ∫H_t + u_t ∫H_{t+1} → 1 - 2ν' along the interchanges. -/
theorem switch_tendsto (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) :
    Tendsto (fun t => ((row α t).v:ℝ) * (∫ x, holes ⊤ T ρ τ t x) +
      (row α t).u * ∫ x, holes ⊤ T ρ τ (t+1) x) (swf α) (𝓝 (1 - 2 * nuS α ⊤ ρ τ)) := by
  have h1 := (C.hasSum_nu hL).tendsto_sum_nat.mono_left (swf_le (α := α))
  refine ((h1.const_mul 2).const_sub 1).congr' ?_
  filter_upwards [swf_sw, swf_ge 1] with t h2 h3
  exact (C.switch_mass hL h3 h2).2.1.symm

theorem nu_le (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) : nuS α ⊤ ρ τ ≤ 1/2 :=
  le_of_tendsto' (C.hasSum_nu hL).tendsto_sum_nat (C.nu_partial_le hL)

theorem nu_nonneg (hL : IsLen α N) (C : Competitor α N T ρ τ) : 0 ≤ nuS α N ρ τ :=
  tsum_nonneg (spc_nonneg (fun j h1 h2 => mul_nonneg (Nat.cast_nonneg _) (C.ρ_nonneg h1 h2))
    fun j _ h2 => mul_nonneg (Nat.cast_nonneg _) (C.τ_nonneg h2))

/-- (4.32) for the sum ν'. -/
theorem nu_terminal {J : ℕ} (hL : IsLen α J) (C : Competitor α J T ρ τ) :
    1 - 2 * nuS α J ρ τ = ((row α J).u + (row α J).v) * ∫ x, (T J x - ρ J x - τ x) := by
  obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := (hL.last J rfl).1; omega⟩
  have h1 := (hasSum_spc t (fun i => ((row α i).u:ℝ) * ∫ x, ρ i x)
    (fun i => ((row α i).v:ℝ) * ∫ x, τ x)).tsum_eq
  unfold nuS
  rw [h1]
  exact C.terminal_mass hL

/-- The masses ∫H_t and ∫H_{t+1} vanish along the interchanges, even with weights v_t, u_t
divided by any diverging factor. -/
theorem mass_bound (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) {t : ℕ} (h1 : 1 ≤ t)
    (hs : (row α t).sw) : (∫ x, holes ⊤ T ρ τ t x) ≤ ((row α t).v:ℝ)⁻¹ ∧
      (∫ x, holes ⊤ T ρ τ (t+1) x) ≤ ((row α t).u:ℝ)⁻¹ := by
  have h2 := C.switch_mass hL h1 hs
  have h3 := C.H_mass_nonneg h1 le_top
  have h4 := C.H_mass_nonneg (show 1 ≤ t+1 by omega) le_top
  have hv : (0:ℝ) < (row α t).v := by exact_mod_cast v_pos α t
  have hu : (0:ℝ) < (row α t).u := by exact_mod_cast u_pos α t h1
  have h5 := h2.2.1.le.trans h2.2.2
  constructor
  · rw [← one_div, le_div_iff₀ hv]
    nlinarith [mul_nonneg hu.le h4]
  · rw [← one_div, le_div_iff₀ hu]
    nlinarith [mul_nonneg hv.le h3]

theorem mass_tendsto (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) :
    Tendsto (fun t => ∫ x, holes ⊤ T ρ τ t x) (swf α) (𝓝 0) ∧
      Tendsto (fun t => ∫ x, holes ⊤ T ρ τ (t+1) x) (swf α) (𝓝 0) := by
  have hv := (hL.isInf.tendsto_v hL.pos hL.le_half).inv_tendsto_atTop.mono_left (swf_le (α := α))
  have hu := (hL.isInf.tendsto_u hL.pos hL.le_half).inv_tendsto_atTop.mono_left (swf_le (α := α))
  constructor
  · refine squeeze_zero' ?_ ?_ hv
    · filter_upwards [swf_ge 1] with t h1 using C.H_mass_nonneg h1 le_top
    · filter_upwards [swf_sw, swf_ge 1] with t h2 h1 using (C.mass_bound hL h1 h2).1
  · refine squeeze_zero' ?_ ?_ hu
    · exact Eventually.of_forall fun t => C.H_mass_nonneg (by omega) le_top
    · filter_upwards [swf_sw, swf_ge 1] with t h2 h1 using (C.mass_bound hL h1 h2).2

end Competitor

/-! ### Boundary terms -/

theorem conv_abs_le {k : ℝ → ℝ} (h : Half k) (φ : ℝ →ᵇ ℝ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (x : ℝ) :
    |conv k φ x| ≤ M / 2 := by
  have h1 := h.S.cv_mono (h.bm φ) (BM.const M) (fun y => (le_abs_self _).trans (hM y)) x
  have h2 := h.S.cv_mono (BM.const (-M)) (h.bm φ) (fun y => (abs_le.1 (hM y)).1) x
  rw [h.S.cv_const] at h1 h2
  rw [h.conv_eq]
  exact abs_le.2 ⟨by linarith, h1⟩

/-- |∫ H (s_c * φ)| ≤ (M/2) ∫H for H ≥ 0 and |φ| ≤ M. -/
theorem pair_abs_le {k : ℝ → ℝ} (h : Half k) (φ : ℝ →ᵇ ℝ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    {H : ℝ → ℝ} (hH : Integrable H) (h0 : ∀ᵐ x, 0 ≤ H x) :
    |∫ x, H x * conv k φ x| ≤ M / 2 * ∫ x, H x := by
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (mul_bdd_int hH (h.conv_bm φ)).abs (hH.const_mul _) ?_
  filter_upwards [h0] with x hx
  change |H x * conv k φ x| ≤ M / 2 * H x
  rw [abs_mul, abs_of_nonneg hx, mul_comm]
  exact mul_le_mul_of_nonneg_right (conv_abs_le h φ hM x) hx

theorem Competitor.bdy_abs {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (hL : IsLen α N)
    (C : Competitor α N T ρ τ) (φ : ℕ → ℝ →ᵇ ℝ) {t : ℕ} (h1 : 1 ≤ t) (h2 : (t:ℕ∞) < N) {M : ℝ}
    (hM : ∀ x, |φ (t+1) x| ≤ M) (hM' : ∀ x, |φ t x| ≤ M) :
    |bdy α (holes N T ρ τ) φ (t+1)| ≤
      M / 2 * ((∫ x, holes N T ρ τ t x) + ∫ x, holes N T ρ τ (t+1) x) := by
  have h3 := hL.succ_le h2
  have hk := half_sP (hL.c_pos (show 1 ≤ t+1 by omega) h3)
  have e1 := pair_abs_le hk (φ (t+1)) hM (C.int_H h1 h2.le) (C.H_nonneg h1 h2.le)
  have e2 := pair_abs_le hk (φ t) hM' (C.int_H (by omega) h3) (C.H_nonneg (by omega) h3)
  have hs : ∀ i, |(row α i).σ| = 1 := fun i => by
    rcases sg_cases α i with h | h <;> rw [h] <;> norm_num
  unfold bdy
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, hs, hs, one_mul, one_mul, mul_add]
  exact add_le_add e1 e2

/-! ### Energy -/

/-- e_* = 4π sin(πα) (s_α * K_{1-α})(0). -/
def eStar (α : ℝ) : ℝ := 4 * π * Real.sin (π * α) * conv (sP α) (KK (1-α)) 0

theorem conv_zero (c : ℝ) (f : ℝ → ℝ) : conv (sP c) f 0 = ∫ x, sP c x * f x := by
  unfold conv
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [zero_sub, sP_neg])

namespace Competitor
variable {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem energy_row (hL : IsLen α N) (C : Competitor α N T ρ τ) {j : ℕ}
    (h2 : ((j+1:ℕ):ℕ∞) ≤ N) : (∫ x, T (j+1) x * gK α (j+1) x) -
      ∫ x, holes N T ρ τ (j+1) x * KP α N (fun i => gK α i) (j+1) x =
    spc N (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
      (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x) j +
        if j = 0 then ∫ x, holes N T ρ τ 1 x * sP α x else 0 := by
  have h1 : 1 ≤ j+1 := by omega
  have hb : ∀ φ : ℝ →ᵇ ℝ, BM φ := fun φ =>
    ⟨(map_continuous φ).measurable, ‖φ‖, φ.norm_coe_le_norm⟩
  have hI := (hL.adm h1 h2).inv (j+1) le_rfl
  have hA0 : 0 < (row α (j+1)).A := hI.c_pos.trans_le hI.c_le
  have hA := hL.A_lt h1 h2
  have hs : BM (sP α) := ⟨(continuous_sP hL.pos).measurable, by
    obtain ⟨M, hM⟩ := (den_sP hL.pos).bdd
    exact ⟨M, fun x => by rw [Real.norm_of_nonneg (sP_pos hL.pos x).le]; exact hM x⟩⟩
  have iH := C.int_H h1 h2
  have iT := mul_bdd_int (C.int_T _ h1 h2) (hb (gK α (j+1)))
  have iHg := mul_bdd_int iH (hb (gK α (j+1)))
  -- the pairing with 𝒦 g'
  have e1 : ∫ x, holes N T ρ τ (j+1) x * KP α N (fun i => gK α i) (j+1) x =
      (∫ x, holes N T ρ τ (j+1) x * gK α (j+1) x) -
        if j = 0 then ∫ x, holes N T ρ τ 1 x * sP α x else 0 := by
    have : ∀ x, KP α N (fun i => gK α i) (j+1) x = gK α (j+1) x - if j + 1 = 1 then sP α x else 0 :=
      gK_eq hL h1 h2
    simp only [this]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [zero_add, ite_true, mul_sub]
      exact integral_sub iHg (mul_bdd_int iH hs)
    · simp only [ite_eq_right (show ¬ j + 1 = 1 by omega), ite_eq_right hj.ne', sub_zero]
  rw [e1, ← sub_add, ← integral_sub iT iHg]
  congr 1
  have hK : ∀ x, gK α (j+1) x = (row α (j+1)).σ * KK (row α (j+1)).A x := fun x => by
    rw [gK_apply, Kd_of hA0 hA]
  have iρ : Integrable fun x => KK (row α (j+1)).A x * ρ (j+1) x := by
    refine ((C.int_ρ _ h1 h2).bdd_mul (c := KK (row α (j+1)).A 0)
      (continuous_KK hA0 hA).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
    rw [Real.norm_of_nonneg (KK_pos hA0 hA x).le]; exact KK_le hA0 hA x
  unfold spc
  rw [ite_eq_left h2]
  by_cases h3 : ((j+1:ℕ):ℕ∞) = N
  · have hd := (hL.last (j+1) h3.symm).2
    have hAc : (row α (j+1)).A = (row α (j+1)).c := sub_eq_zero.1 hd
    have iτ : Integrable fun x => KK (row α (j+1)).A x * τ x := by
      refine ((C.int_τ _ h3).bdd_mul (c := KK (row α (j+1)).A 0)
        (continuous_KK hA0 hA).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
      rw [Real.norm_of_nonneg (KK_pos hA0 hA x).le]; exact KK_le hA0 hA x
    rw [ite_eq_left h3]
    beta_reduce
    rw [← hAc, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iρ.const_mul _) (iτ.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [holes, hK, ite_eq_left h3]; ring
  · rw [ite_eq_right h3, add_zero]
    beta_reduce
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [holes, hK, ite_eq_right h3]; ring

theorem energy_prefix (hL : IsLen α N) (C : Competitor α N T ρ τ) (t : ℕ)
    (ht : ((t+1:ℕ):ℕ∞) ≤ N) :
    ∑ j ∈ Finset.range (t+1), spc N (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
      (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x) j =
        conv (sP α) (KK (1-α)) 0 - conv (sP α) (holes N T ρ τ 1) 0 -
          if ((t+1:ℕ):ℕ∞) < N then bdy α (holes N T ρ τ) (gK α) (t+1+1) else 0 := by
  have h1 := C.pair hL (gK α) t ht
  have h2 : ∑ j ∈ Finset.range (t+1), ((∫ x, T (j+1) x * gK α (j+1) x) -
      ∫ x, holes N T ρ τ (j+1) x * KP α N (fun i => gK α i) (j+1) x) =
      ∑ j ∈ Finset.range (t+1), spc N (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
        (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x) j +
      ∫ x, holes N T ρ τ 1 x * sP α x := by
    rw [Finset.sum_congr rfl fun j hj => C.energy_row hL (le_trans
      (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)) ht), Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.range (t+1)) 0, ite_eq_left (Finset.mem_range.2 (Nat.succ_pos t))]
  have h3 : ∫ x, sP α x * gK α 1 x = conv (sP α) (KK (1-α)) 0 := by
    rw [conv_zero]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h4 : gK α 1 x = 1 * Kd (1-α) x := rfl
    simp only [h4, one_mul, Kd_of (show 0 < 1 - α by linarith [hL.pos, hL.le_half])
      (show 1 - α < 1 by linarith [hL.pos])]
  have h4 : ∫ x, holes N T ρ τ 1 x * sP α x = conv (sP α) (holes N T ρ τ 1) 0 := by
    rw [conv_zero]; simp only [mul_comm]
  rw [h2, h3, h4] at h1
  linear_combination h1

/-- (4.33): e' = e_* - 4π sin(πα) (s_α * H_1)(0), for every competitor on a finite or an
infinite table; the series converges absolutely. -/
theorem energy_eq (hL : IsLen α N) (C : Competitor α N T ρ τ) :
    Summable (spc N (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
      (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x)) ∧
    enS α N ρ τ = eStar α - 4 * π * Real.sin (π * α) * conv (sP α) (holes N T ρ τ 1) 0 := by
  have key : HasSum (spc N (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
      (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x))
      (conv (sP α) (KK (1-α)) 0 - conv (sP α) (holes N T ρ τ 1) 0) := by
    induction N using ENat.recTopCoe with
    | top =>
      have hsum : Summable (spc ⊤ (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
          (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x)) := by
        rw [spc_top]
        refine Summable.of_norm_bounded (((C.hasSum_nu hL).summable).mul_left (KK (1-α) 0))
          fun j => ?_
        have hI := (hL.adm (show 1 ≤ j+1 by omega) le_top).inv (j+1) le_rfl
        have hA0 : 0 < (row α (j+1)).A := hI.c_pos.trans_le hI.c_le
        have hA := hL.A_lt (show 1 ≤ j+1 by omega) le_top
        have hM : ∀ x, KK (row α (j+1)).A x ≤ KK (1-α) 0 := fun x => (KK_le hA0 hA x).trans
          (KK_zero_mono hA0 (hL.A_le (by omega) le_top) (by linarith [hL.pos]))
        have hM0 : 0 ≤ KK (1-α) 0 := (KK_pos hA0 hA 0).le.trans (hM 0)
        have hs : |(row α (j+1)).σ| = 1 := by
          rcases sg_cases α (j+1) with h | h <;> rw [h] <;> norm_num
        have h5 : |∫ x, KK (row α (j+1)).A x * ρ (j+1) x| ≤ KK (1-α) 0 * ∫ x, ρ (j+1) x := by
          refine abs_integral_le_integral_abs.trans ?_
          rw [← integral_const_mul]
          have iρ := (C.int_ρ (j+1) (by omega) le_top).bdd_mul (c := KK (row α (j+1)).A 0)
            (continuous_KK hA0 hA).aestronglyMeasurable (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (KK_pos hA0 hA x).le]; exact KK_le hA0 hA x)
          refine integral_mono_ae iρ.abs ((C.int_ρ (j+1) (by omega) le_top).const_mul _) ?_
          filter_upwards [C.ρ_mem (j+1) (by omega) le_top] with x hx
          change |KK (row α (j+1)).A x * ρ (j+1) x| ≤ _ * ρ (j+1) x
          rw [abs_of_nonneg (mul_nonneg (KK_pos hA0 hA x).le hx.1)]
          exact mul_le_mul_of_nonneg_right (hM x) hx.1
        rw [Real.norm_eq_abs, abs_mul, hs, one_mul]
        refine h5.trans (mul_le_mul_of_nonneg_left ?_ hM0)
        have h6 : (1:ℝ) ≤ (row α (j+1)).u := by exact_mod_cast u_pos α (j+1) (by omega)
        nlinarith [C.ρ_nonneg (show 1 ≤ j+1 by omega) le_top]
      have h1 := hsum.hasSum.tendsto_sum_nat.mono_left (swf_le (α := α))
      haveI := hL.isInf.swf_neBot hL.pos hL.le_half
      have h2 : Tendsto (fun t => bdy α (holes ⊤ T ρ τ) (gK α) (t+1)) (swf α) (𝓝 0) := by
        have h3 := ((C.mass_tendsto hL).1.add (C.mass_tendsto hL).2).const_mul (KK (1-α) 0 / 2)
        rw [add_zero, mul_zero] at h3
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [swf_ge 1] with t h4
        exact C.bdy_abs hL (gK α) h4 (ENat.natCast_lt_top t)
          (gK_abs hL (by omega) le_top) (gK_abs hL h4 le_top)
      have h5 : Tendsto (fun t => ∑ j ∈ Finset.range t,
          spc ⊤ (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
            (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x) j) (swf α)
          (𝓝 (conv (sP α) (KK (1-α)) 0 - conv (sP α) (holes ⊤ T ρ τ 1) 0)) := by
        have h6 := h2.const_sub (conv (sP α) (KK (1-α)) 0 - conv (sP α) (holes ⊤ T ρ τ 1) 0)
        rw [sub_zero] at h6
        refine h6.congr' ?_
        filter_upwards [swf_ge 1] with t h7
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rw [C.energy_prefix hL s le_top, ite_eq_left (ENat.natCast_lt_top _)]
      rw [← tendsto_nhds_unique h1 h5]
      exact hsum.hasSum
    | coe J =>
      obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := (hL.last J rfl).1; omega⟩
      have h1 := C.energy_prefix hL t le_rfl
      rw [ite_eq_right (lt_irrefl _), sub_zero] at h1
      rw [← h1]
      have h0 : ∀ j, j ∉ Finset.range (t+1) →
          spc ((t+1:ℕ):ℕ∞) (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
            (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x) j = 0 := fun j hj => spc_gt (by
        have : t + 1 ≤ j := by simpa using hj
        exact_mod_cast Nat.lt_succ_of_le this)
      exact hasSum_sum_of_ne_finset_zero h0
  refine ⟨key.summable, ?_⟩
  unfold enS eStar
  rw [key.tsum_eq]; ring

end Competitor

#print axioms Competitor.energy_eq
#print axioms Competitor.switch_tendsto
end XXZ.AnnalsGibbs.TBA.Plane
end
