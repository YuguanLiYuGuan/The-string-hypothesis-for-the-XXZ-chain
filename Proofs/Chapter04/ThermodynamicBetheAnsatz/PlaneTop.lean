import AnnalsGibbs.ClaudeTBAPlaneInf

/-!
The easy plane, summary: the particle number, energy and variational statements (4.27), (4.31)-(4.34)
and (4.38) for finite and infinite tables, the unique field with a given particle number, and the
existence, uniqueness and approximation of the solution at irrational angles.

P denotes the function (s_α * h_1)(0) - b e_* of the solution.  Its identification with the physical
pressure p is not part of this file; `Plane.identify` records how it extends from rational to
irrational angles once it is known at the rational ones.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- The statements on particle number, energy and entropy for a table with N ≤ ∞ rows.  In the sums
over species `spc N f g` the terminal row of a finite table contributes f (species +) and g
(species -). -/
structure Variational (α : ℝ) (N : ℕ∞) (b z : ℝ) : Prop where
  /-- the equilibrium densities are admissible -/
  admissible : Competitor α N (TE α b z) (rhoE N α b z) (tauE N α b z)
  /-- (4.31) -/
  mass_prefix : ∀ T ρ τ, Competitor α N T ρ τ → ∀ t : ℕ, 1 ≤ t → (t:ℕ∞) < N →
    1 - 2 * ∑ j ∈ Finset.range t, (row α (j+1)).u * ∫ x, ρ (j+1) x =
      (row α (t+1)).u * (∫ x, holes N T ρ τ t x) -
        (row α (t+1)).σ * (row α t).σ * ((row α t).u * ∫ x, holes N T ρ τ (t+1) x)
  /-- (4.32) at the terminal row of a finite table -/
  mass_terminal : ∀ J : ℕ, N = J → ∀ T ρ τ, Competitor α N T ρ τ →
    1 - 2 * nuS α N ρ τ = ((row α J).u + (row α J).v) * ∫ x, (T J x - ρ J x - τ x)
  /-- (4.38) at the interchanges of an infinite table -/
  mass_switch : N = ⊤ → ∀ T ρ τ, Competitor α N T ρ τ → ∀ t, 1 ≤ t → (row α t).sw →
    0 ≤ (row α t).v * (∫ x, holes N T ρ τ t x) + (row α t).u * ∫ x, holes N T ρ τ (t+1) x ∧
    (row α t).v * (∫ x, holes N T ρ τ t x) + (row α t).u * ∫ x, holes N T ρ τ (t+1) x =
      1 - 2 * ∑ j ∈ Finset.range t, (row α (j+1)).u * ∫ x, ρ (j+1) x ∧
    1 - 2 * ∑ j ∈ Finset.range t, (row α (j+1)).u * ∫ x, ρ (j+1) x ≤ 1
  /-- the sums defining ν', e' and S'_YY converge absolutely -/
  summable : ∀ T ρ τ, Competitor α N T ρ τ →
    Summable (spc N (fun i => (row α i).u * ∫ x, ρ i x) (fun i => (row α i).v * ∫ x, τ x)) ∧
    Summable (spc N (fun i => (row α i).σ * ∫ x, KK (row α i).A x * ρ i x)
      (fun i => -(row α i).σ * ∫ x, KK (row α i).c x * τ x)) ∧
    Summable (spc N (fun i => ∫ x, ent (T i x) (ρ i x)) (fun i => ∫ x, ent (T i x) (τ x)))
  /-- (4.33) -/
  energy : ∀ T ρ τ, Competitor α N T ρ τ →
    enS α N ρ τ = eStar α - 4 * π * Real.sin (π * α) * conv (sP α) (holes N T ρ τ 1) 0
  /-- (4.34) -/
  le : ∀ T ρ τ, Competitor α N T ρ τ →
    entS N T ρ τ - b * enS α N ρ τ + z * (nuS α N ρ τ - 1/2) ≤ Pr α b z
  /-- equality in (4.34) precisely at equilibrium -/
  eq_iff : ∀ T ρ τ, Competitor α N T ρ τ →
    (entS N T ρ τ - b * enS α N ρ τ + z * (nuS α N ρ τ - 1/2) = Pr α b z ↔
      ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → T j =ᵐ[volume] TE α b z j ∧ ρ j =ᵐ[volume] rhoE N α b z j ∧
        ((j:ℕ∞) = N → τ =ᵐ[volume] tauE N α b z))
  /-- P = S_YY - b e + z (ν - 1/2) -/
  value : Pr α b z = entE N α b z - b * enE N α b z + z * (nuE N α b z - 1/2)
  /-- e = -P_b -/
  deriv_b : HasDerivAt (fun b => Pr α b z) (-enE N α b z) b
  /-- ν - 1/2 = P_z -/
  deriv_z : HasDerivAt (fun z => Pr α b z) (nuE N α b z - 1/2) z

variable {α : ℝ} {N : ℕ∞}

/-- (4.31)-(4.34) and (4.38) for every table, for all real z if it is finite and for z ≤ 0 if it
is infinite. -/
theorem variational (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : N = ⊤ → z ≤ 0) :
    Variational α N b z where
  admissible := eqComp hL b z
  mass_prefix _ _ _ C _ h1 ht := C.prefix_mass hL h1 ht
  mass_terminal J hJ T ρ τ C := by subst hJ; exact C.nu_terminal hL
  mass_switch hN T ρ τ C t h1 hs := by subst hN; exact C.switch_mass hL h1 hs
  summable _ _ _ C := ⟨C.summable_nu hL, (C.energy_eq hL).1, (C.identity hL b z).1⟩
  energy _ _ _ C := (C.energy_eq hL).2
  le _ _ _ C := C.le_Pr hL b z
  eq_iff _ _ _ C := C.eq_iff hL b z hz
  value := (Pr_eq_equilibrium hL b z hz).symm
  deriv_b := hasDerivAt_Pr_b hL b z hz
  deriv_z := by
    induction N using ENat.recTopCoe with
    | top => exact hasDerivAt_Pr_z_inf hL b (hz rfl)
    | coe J => exact hasDerivAt_Pr_z hL b z

/-- Proposition 4.6, the statements on P for a finite table, for all real b and z: the two formulas
of (4.27) and (4.31)-(4.34). -/
theorem prop_4_6_P {J : ℕ} (h : Complete α J) (b z : ℝ) : Variational α J b z ∧
    HasDerivAt (fun z => Pr α b z) (((row α J).u + (row α J).v) / 2 * ∫ x, (tot α b z J).fn x *
      (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1)) z := by
  have h1 := variational h.isLen b (z := z) fun h => absurd h (ENat.natCast_ne_top J)
  refine ⟨h1, ?_⟩
  rw [← nuE_terminal h.isLen b z]
  exact h1.deriv_z

/-! ### The field with a given particle number -/

theorem continuousOn_nuE (hL : IsLen α N) (b : ℝ) : ContinuousOn (fun z => nuE N α b z) (Iic 0) := by
  induction N using ENat.recTopCoe with
  | top =>
    intro z hz
    haveI : (𝓝[Iic 0] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hz)
    exact tendsto_nuE (N' := fun _ : ℝ => ⊤) (a := fun _ => α) (b := fun _ => b) (z := fun x => x)
      hL tendsto_const_nhds (fun _ => hL) tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
  | coe J =>
    exact ((continuous_nuE hL).comp (continuous_const.prodMk continuous_id)).continuousOn

theorem nuE_nonneg (hL : IsLen α N) (b z : ℝ) : 0 ≤ nuE N α b z := (eqComp hL b z).nu_nonneg hL

/-- ν tends to zero as z → -∞. -/
theorem tendsto_nuE_atBot (hL : IsLen α N) (b : ℝ) :
    Tendsto (fun z => nuE N α b z) atBot (𝓝 0) := by
  obtain ⟨D, hDd⟩ : ∃ D, D = 4 * π * Real.sin (π * α) * |b| * bdC α := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑' i : ℕ, Real.exp (-((2:ℝ)/2)) ^ (i + (0+1)) := ⟨_, rfl⟩
  have hB := bdC_pos α
  have hM0 : 0 ≤ M := hM ▸ tsum_nonneg fun i => by positivity
  have h1 : Tendsto (fun z : ℝ => 4 * Real.exp D * bdC α * (1 + M) / (-z)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
  refine squeeze_zero' (Eventually.of_forall fun z => nuE_nonneg hL b z) ?_ h1
  filter_upwards [eventually_le_atBot (-2:ℝ)] with z hz
  have hy : 0 < -z := by linarith
  have h2 := (nu_tail hL hy (b := b) (z := z) (by linarith) (D := D)
    (fun j => by rw [hDd]; exact dev_norm hL.pos hL.le_half b z j) le_rfl 0).2
  rw [Finset.sum_range_zero, zero_add] at h2
  refine h2.trans ?_
  have e1 : Real.exp (-(-z)) ≤ 1/2 := by
    have h3 := Real.add_one_le_exp (-z)
    rw [Real.exp_neg]
    calc (Real.exp (-z))⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ two_pos (by linarith)
      _ = 1/2 := by norm_num
  have e2 : tailB α (-z) 0 ≤ 2 / (-z) * (1 + M) := by
    unfold tailB
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
      positivity
    · rw [hM]
      refine (geom_summable hy 0).tsum_le_tsum (fun i => ?_) (geom_summable two_pos 0)
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) _
  have e3 : Real.exp D * bdC α / (1 - Real.exp (-(-z))) ≤ 2 * (Real.exp D * bdC α) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 < Real.exp D * bdC α := by positivity
    nlinarith
  calc _ ≤ 2 * (Real.exp D * bdC α) * (2 / (-z) * (1 + M)) :=
        mul_le_mul e3 e2 (by unfold tailB; positivity) (by positivity)
    _ = _ := by ring

theorem chi_three (z : ℝ) : chi z (1 + 2*1) = 4 * Real.cosh (z/2) ^ 2 - 1 := by
  have h1 := chi_rec z 0
  have h2 := chi_rec z 1
  rw [chi_zero, chi_one] at h1
  rw [chi_one] at h2
  rw [show 1 + 2*1 = 1 + 2 by rfl, h2, show 1 + 1 = 0 + 2 by rfl, h1]
  ring

/-- ν is strictly increasing on z ≤ 0. -/
theorem strictMonoOn_nuE (hL : IsLen α N) (b : ℝ) :
    StrictMonoOn (fun z => nuE N α b z) (Iic 0) := by
  intro z₁ hz₁ z₂ hz₂ h12
  have h1 := Pr_subgradient hL b z₁ b z₂ fun _ => hz₁
  have h2 := Pr_subgradient hL b z₂ b z₁ fun _ => hz₂
  by_contra hne
  have h3 : nuE N α b z₂ ≤ nuE N α b z₁ := not_lt.1 hne
  have h4 : 0 ≤ (z₂ - z₁) * (nuE N α b z₁ - nuE N α b z₂) :=
    mul_nonneg (by linarith) (by linarith)
  have h6 := Pr_eq_equilibrium hL b z₁ fun _ => hz₁
  -- the equilibrium at z₁ is also the maximizer at z₂
  have h7 : entS N (TE α b z₁) (rhoE N α b z₁) (tauE N α b z₁) - b * enS α N (rhoE N α b z₁)
      (tauE N α b z₁) + z₂ * (nuS α N (rhoE N α b z₁) (tauE N α b z₁) - 1/2) = Pr α b z₂ := by
    refine le_antisymm ((eqComp hL b z₁).le_Pr hL b z₂) ?_
    change Pr α b z₂ ≤ entE N α b z₁ - b * enE N α b z₁ + z₂ * (nuE N α b z₁ - 1/2)
    linarith
  obtain ⟨a1, a2, a3⟩ :=
    ((eqComp hL b z₁).eq_iff hL b z₂ fun _ => hz₂).1 h7 1 le_rfl hL.one_le
  have hN := hL.eq_len
  have hpos : ∀ x, 0 < (tot α b z₂ 1).fn x := fun x =>
    (pos_all hL.pos hL.le_half b z₂ 1 le_rfl (hN ▸ hL.one_le) x).1
  have hth : ∀ x, thE N α b z₁ 1 x = thE N α b z₂ 1 x := by
    have h8 : thE N α b z₁ 1 =ᵐ[volume] thE N α b z₂ 1 := by
      filter_upwards [a1, a2] with x h9 h10
      have h11 : (tot α b z₁ 1).fn x = (tot α b z₂ 1).fn x := h9
      have h12 : (tot α b z₁ 1).fn x * thE N α b z₁ 1 x = (tot α b z₂ 1).fn x * thE N α b z₂ 1 x := h10
      rw [h11] at h12
      exact mul_left_cancel₀ (hpos x).ne' h12
    exact congrFun ((Continuous.ae_eq_iff_eq volume (continuous_thE _ _ _ _ _)
      (continuous_thE _ _ _ _ _)).1 h8)
  by_cases hd : ((1:ℕ):ℕ∞) = N
  · -- one row: compare the two terminal fillings
    have h5 : N.toNat = 1 := by rw [← hd]; rfl
    have h8 : ∀ᵐ x, thm α z₁ 1 (lE α b z₁ 1 x) = thm α z₂ 1 (lE α b z₂ 1 x) := by
      filter_upwards [a1, a3 hd] with x h9 h10
      have h11 : (tot α b z₁ 1).fn x = (tot α b z₂ 1).fn x := h9
      unfold tauE at h10
      rw [h5, h11] at h10
      exact mul_left_cancel₀ (hpos x).ne' h10
    obtain ⟨x, hx⟩ := h8.exists
    have h9 := hth x
    have e1 : ∀ z, thE N α b z 1 x = thp α z 1 (lE α b z 1 x) := fun z => ite_eq_left hd
    rw [e1, e1] at h9
    unfold thp at h9
    unfold thm at hx
    have c1 := Real.exp_injective (add_left_cancel (inv_injective h9))
    have c2 := Real.exp_injective (add_left_cancel (inv_injective hx))
    have e2 : ∀ z, (row α 1).gam z = z := fun z => by
      change ((1 + 1 : ℕ):ℝ) * z / 2 = z
      push_cast; ring
    rw [e2, e2] at c1 c2
    linarith
  · have hd1 : (row α 1).d ≠ 0 := (hL.d_pos 1 le_rfl (lt_of_le_of_ne hL.one_le hd)).ne'
    have e1 : ∀ z x, thE N α b z 1 x = (1 + Real.exp (lE α b z 1 x))⁻¹ := fun z x => ite_eq_right hd
    have c1 : ∀ x, (dev α b z₁ 1).fn x - (dev α b z₂ 1).fn x = lP0 α z₂ 1 - lP0 α z₁ 1 := fun x => by
      have h9 := hth x
      rw [e1, e1] at h9
      have := Real.exp_injective (add_left_cancel (inv_injective h9))
      rw [lE_apply, lE_apply] at this
      linarith
    have c2 : Integrable fun _ : ℝ => lP0 α z₂ 1 - lP0 α z₁ 1 :=
      ((dev α b z₁ 1).integrable.sub (dev α b z₂ 1).integrable).congr (Eventually.of_forall c1)
    have c3 : lP0 α z₂ 1 - lP0 α z₁ 1 = 0 := by
      rcases integrable_const_iff.1 c2 with h | h
      · exact h
      · exact absurd h.measure_univ_lt_top (by simp)
    have e2 : ∀ z, lP0 α z 1 = Real.log (chi z (1 + 2*1)) := fun z => by
      have : lP0 α z 1 = (row α 1).refL z := ite_eq_right hd1
      rw [this]
      change Real.log (chi z 1 * chi z (1 + 2*1) / chi z 1 ^ 2) = _
      rw [chi_one, one_mul, one_pow, div_one]
    rw [e2, e2] at c3
    have c4 : chi z₂ (1 + 2*1) = chi z₁ (1 + 2*1) :=
      Real.log_injOn_pos (chi_pos _ (by norm_num)) (chi_pos _ (by norm_num)) (sub_eq_zero.1 c3)
    rw [chi_three, chi_three] at c4
    have c5 : Real.cosh (z₂/2) < Real.cosh (z₁/2) := by
      rw [Real.cosh_lt_cosh, abs_of_nonpos (by linarith [Set.mem_Iic.1 hz₂]),
        abs_of_nonpos (by linarith [Set.mem_Iic.1 hz₁])]
      linarith
    nlinarith [Real.one_le_cosh (z₂/2)]

/-- For every 0 < ν₀ ≤ 1/2 there is a unique z ≤ 0 with P_z(b, z) = ν₀ - 1/2. -/
theorem exists_unique_field (hL : IsLen α N) (b : ℝ) {ν₀ : ℝ} (h0 : 0 < ν₀) (h1 : ν₀ ≤ 1/2) :
    ∃! z, z ≤ 0 ∧ HasDerivAt (fun z => Pr α b z) (ν₀ - 1/2) z := by
  have key : ∀ z, z ≤ 0 → (HasDerivAt (fun z => Pr α b z) (ν₀ - 1/2) z ↔ nuE N α b z = ν₀) := by
    intro z hz
    have h2 := (variational hL b (z := z) fun _ => hz).deriv_z
    refine ⟨fun h => ?_, fun h => h ▸ h2⟩
    have := h2.unique h
    linarith
  obtain ⟨z₁, h2, h3⟩ := (((tendsto_nuE_atBot hL b).eventually (gt_mem_nhds h0)).and
    (eventually_le_atBot 0)).exists
  have h4 : ν₀ ∈ Icc (nuE N α b z₁) (nuE N α b 0) := ⟨h2.le, by rw [nuE_zero hL]; exact h1⟩
  obtain ⟨z, h5, h6⟩ := intermediate_value_Icc h3
    ((continuousOn_nuE hL b).mono fun x hx => hx.2) h4
  refine ⟨z, ⟨h5.2, (key z h5.2).2 h6⟩, fun z' hz' => ?_⟩
  exact (strictMonoOn_nuE hL b).injOn hz'.1 h5.2 (((key z' hz'.1).1 hz'.2).trans h6.symm)

/-! ### Irrational angles -/

/-- The infinite table at an irrational angle: existence, positivity and bounds, and uniqueness of
the potentials and of the densities almost everywhere. -/
theorem irrational_solution (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) :
    -- all rows are ordinary
    (∀ j, 1 ≤ j → 0 < (row α j).d) ∧
    -- existence
    (∀ b z, PlaneSol α ⊤ b z (fun j => lE α b z j) (TE α b z) (fun j => (hole α b z j).fn)) ∧
    -- positivity and bounds in L¹ and L^∞, uniform in the row
    (∀ b z j, 1 ≤ j → (∀ x, 0 < TE α b z j x ∧ 0 < (hole α b z j).fn x) ∧
      ‖tot α b z j‖ ≤ max 1 (1 / (2*π*α)) ∧ ‖hole α b z j‖ ≤ max 1 (1 / (2*π*α)) ∧
      ‖dev α b z j‖ ≤ 4 * π * Real.sin (π * α) * |b| * max 1 (1 / (2*π*α))) ∧
    -- uniqueness of l among measurable functions with sup_j ‖l_j - l_j⁰‖_∞ < ∞
    (∀ b z C, ∀ l : ℕ → ℝ → ℝ, (∀ j : ℕ, 1 ≤ j → AEStronglyMeasurable (l j) volume) →
      (∀ j : ℕ, 1 ≤ j → ∀ᵐ x, |l j x - lP0 α z j| ≤ C) →
      (∀ j : ℕ, 1 ≤ j → ∀ᵐ x, l j x =
        (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) +
          KP α ⊤ (fun i y => hP α z i (l i y)) j x) →
      ∀ j, 1 ≤ j → l j =ᵐ[volume] lE α b z j) ∧
    -- uniqueness of the densities among all competitors with the equilibrium fillings
    ∀ b z T ρ τ, Competitor α ⊤ T ρ τ →
      (∀ j : ℕ, 1 ≤ j → ∀ᵐ x, ρ j x = T j x * (1 + Real.exp (lE α b z j x))⁻¹) →
      ∀ j, 1 ≤ j → T j =ᵐ[volume] TE α b z j := by
  have hL := inf_of_irrational h0 h hi
  have hN := hL.eq_len
  refine ⟨fun j h1 => hL.isInf j h1, fun b z => ?_, fun b z j h1 => ⟨fun x => ?_, ?_, ?_, ?_⟩,
    fun b z C l hm hb he j hj => unique_nl_inf hL hm hb he hj, fun b z T ρ τ C hf j h1 => ?_⟩
  · have h1 := planeSol h0 h b z
    rw [← hN] at h1
    exact h1
  · exact pos_all h0 h b z j h1 (hN ▸ le_top) x
  · exact tot_norm h0 h b z j
  · exact hole_norm h0 h b z j
  · exact dev_norm h0 h b z j
  · refine C.densities hL b z (fun j h1 _ => ?_) h1 le_top
    filter_upwards [hf j h1] with x hx
    refine ⟨?_, fun h => absurd h (ENat.natCast_ne_top j)⟩
    rw [hx]
    exact congrArg _ (ite_eq_right (ENat.natCast_ne_top j)).symm

/-- Approximation of an irrational angle by arbitrary angles in (0, 1/2], jointly in (b, z).  The
prefix of the table stabilizes, l - l⁰, T and H converge in L¹ and uniformly on each row, ρ
converges in L¹ on each row, and P, e, ν, S converge. -/
theorem irrational_limit (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {a b z : ι → ℝ} {b₀ z₀ : ℝ} (ha0 : ∀ n, 0 < a n)
    (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 b₀))
    (hz : Tendsto z l (𝓝 z₀)) :
    (∀ j : ℕ, ∀ᶠ n in l, (j:ℕ∞) < len (a n) ∧ Agree (a n) α j) ∧
    (∀ j : ℕ, 1 ≤ j → Tendsto (fun n => dev (a n) (b n) (z n) j) l (𝓝 (dev α b₀ z₀ j)) ∧
      Tendsto (fun n => tot (a n) (b n) (z n) j) l (𝓝 (tot α b₀ z₀ j)) ∧
      Tendsto (fun n => hole (a n) (b n) (z n) j) l (𝓝 (hole α b₀ z₀ j)) ∧
      Tendsto (fun n => ∫ x, |rhoE (len (a n)) (a n) (b n) (z n) j x - rhoE ⊤ α b₀ z₀ j x|) l
        (𝓝 0)) ∧
    Tendsto (fun n => Pr (a n) (b n) (z n)) l (𝓝 (Pr α b₀ z₀)) ∧
    Tendsto (fun n => enE (len (a n)) (a n) (b n) (z n)) l (𝓝 (enE ⊤ α b₀ z₀)) ∧
    ((∀ᶠ n in l, z n ≤ 0) →
      Tendsto (fun n => nuE (len (a n)) (a n) (b n) (z n)) l (𝓝 (nuE ⊤ α b₀ z₀)) ∧
      Tendsto (fun n => entE (len (a n)) (a n) (b n) (z n)) l (𝓝 (entE ⊤ α b₀ z₀))) := by
  have hL := inf_of_irrational h0 h hi
  have hN := fun n => isLen_len (ha0 n) (ha2 n)
  have h1 := tendsto_Pr hL ha hN hb hz
  have h2 := tendsto_enE hL ha hN hb hz
  refine ⟨fun j => ?_, fun j hj => ?_, h1, h2, fun hz' => ?_⟩
  · filter_upwards [hL.same ha hN j, hL.isInf.agree h ha ha2 j] with n h3 h4
    exact ⟨h3.1, h4⟩
  · obtain ⟨h3, h4, h5⟩ := hL.isInf.tendsto_all h0 h ha0 ha2 ha hb hz hj
    exact ⟨h3, h4, h5, tendsto_rho_L1 hj ((hL.same ha hN j).mono fun _ h => h.2) hz h3 h4⟩
  · have h3 := tendsto_nuE hL ha hN hb hz hz'
    refine ⟨h3, ?_⟩
    have h4 := (h1.add (hb.mul h2)).sub (hz.mul (h3.sub_const (1/2)))
    have e0 : Pr α b₀ z₀ + b₀ * enE ⊤ α b₀ z₀ - z₀ * (nuE ⊤ α b₀ z₀ - 1/2) = entE ⊤ α b₀ z₀ := by
      rw [← Pr_eq_equilibrium hL b₀ z₀ fun _ => le_of_tendsto hz hz']; ring
    rw [e0] at h4
    refine h4.congr' ?_
    filter_upwards [hz'] with n h5
    rw [← Pr_eq_equilibrium (hN n) (b n) (z n) fun _ => h5]; ring

/-- How the identification of the pressure extends to irrational angles.  The two hypotheses on p
are the only input: p = P at rational angles and continuity of p in the angle. -/
theorem identify {p : ℝ → ℝ → ℝ → ℝ}
    (hp : ∀ α b z, 0 < α → α ≤ 1/2 → ¬ Irrational α → p α b z = Pr α b z)
    (hc : ∀ b z, ContinuousOn (fun α => p α b z) (Ioc 0 (1/2))) (h0 : 0 < α) (h : α ≤ 1/2)
    (b z : ℝ) : p α b z = Pr α b z := by
  by_cases hi : Irrational α
  · have h1 : α < 1/2 := lt_of_le_of_ne h fun e => by
      refine hi ⟨1/2, ?_⟩
      rw [e]; push_cast; rfl
    have hd : Dense {x : ℝ | ¬ Irrational x} := by
      refine Rat.denseRange_cast.mono ?_
      rintro x ⟨q, rfl⟩
      exact Rat.not_irrational q
    have h2 : α ∈ closure (Ioo 0 (1/2) ∩ {x : ℝ | ¬ Irrational x}) :=
      hd.open_subset_closure_inter isOpen_Ioo ⟨h0, h1⟩
    obtain ⟨a, h3, h4⟩ := mem_closure_iff_seq_limit.1 h2
    have h5 := (irrational_limit h0 h hi (fun n => (h3 n).1.1) (fun n => (h3 n).1.2.le) h4
      (tendsto_const_nhds (x := b)) (tendsto_const_nhds (x := z))).2.2.1
    have h6 : Tendsto (fun n => p (a n) b z) atTop (𝓝 (p α b z)) :=
      ((hc b z) α ⟨h0, h⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h4, Eventually.of_forall fun n => ⟨(h3 n).1.1, (h3 n).1.2.le⟩⟩)
    refine tendsto_nhds_unique h6 (h5.congr fun n => ?_)
    exact (hp (a n) b z (h3 n).1.1 (h3 n).1.2.le (h3 n).2).symm
  · exact hp α b z h0 h hi

#print axioms variational
#print axioms prop_4_6_P
#print axioms exists_unique_field
#print axioms irrational_solution
#print axioms irrational_limit
#print axioms identify
end XXZ.AnnalsGibbs.TBA.Plane
end
