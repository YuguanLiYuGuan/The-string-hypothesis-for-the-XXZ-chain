import AnnalsGibbs.ClaudeTBAGapB7

/-!
Three remarks of Section 4.4 of the paper.  Integrable solutions of the density equation are bounded in every row
(08_easyplane.tex:366, 441-442); the squared norms at the starts of the runs are summable (419-423); at z = 0 the two rows
after an interchange have reference fillings at least 1/9, which bounds the masses of the holes (456-462).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α : ℝ} {N : ℕ∞}

/-! ### Integrable densities are bounded -/

/-- **Integrable solutions are bounded by convolution** (08_easyplane.tex:366, 441-442): for every competitor on every table
the densities ρ_j ≤ T_j and H_j of a row, and ρ₋ in the terminal row, are almost everywhere bounded. -/
theorem Competitor.bounded {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (C : Competitor α N T ρ τ) (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) : ∃ M : ℝ, ∀ᵐ x, (0 ≤ ρ j x ∧ ρ j x ≤ T j x ∧ T j x ≤ M) ∧
      (0 ≤ holes N T ρ τ j x ∧ holes N T ρ τ j x ≤ 2 * M) ∧ ((j:ℕ∞) = N → 0 ≤ τ x ∧ τ x ≤ M) := by
  obtain ⟨B, hB⟩ := KP_bdd hL (f := fun i y => (row α i).σ * holes N T ρ τ i y)
    (fun i a b => (LL.of_int (C.int_H a b)).sg α i) h1 h2
  obtain ⟨A, hA⟩ := (den_sP hL.pos).bdd
  have hA0 : 0 ≤ A := (sP_pos hL.pos 0).le.trans (hA 0)
  have hσ : |(row α j).σ| = 1 := by rcases sg_cases α j with h3 | h3 <;> rw [h3] <;> simp
  have hτ : ∀ᵐ x, (j:ℕ∞) = N → 0 ≤ τ x ∧ τ x ≤ T j x := by
    by_cases h3 : (j:ℕ∞) = N
    · filter_upwards [C.τ_mem j h3] with x hx _ using hx
    · exact Eventually.of_forall fun x h4 => absurd h4 h3
  refine ⟨A + ‖B‖, ?_⟩
  filter_upwards [C.eq j h1 h2, C.ρ_mem j h1 h2, C.H_nonneg h1 h2, hτ] with x e hr hH ht
  have hK : KPt α N (holes N T ρ τ) j x ≤ ‖B‖ := by
    refine (le_abs_self _).trans ?_
    unfold KPt
    rw [abs_mul, hσ, one_mul, hB x]
    exact B.norm_coe_le_norm x
  have hs : (if j = 1 then sP α x else 0) ≤ A := by
    split_ifs
    · exact hA x
    · exact hA0
  have hT : T j x ≤ A + ‖B‖ := by rw [e]; exact add_le_add hs hK
  refine ⟨⟨hr.1, hr.2, hT⟩, ⟨hH, ?_⟩, fun h3 => ⟨(ht h3).1, (ht h3).2.trans hT⟩⟩
  unfold holes
  by_cases h3 : (j:ℕ∞) = N
  · rw [ite_eq_left h3]; linarith [hr.1, (ht h3).2]
  · rw [ite_eq_right h3]; linarith [hr.1, hr.2]

/-! ### The norms at the starts of the runs -/

/-- **The squared norms at the starts of the runs are summable** (08_easyplane.tex:420-423): if the norms ‖Y_j‖₂ are at most M
and the sum on the right of (4.26) through every run end t is at most ½ ‖Y_t‖ ‖Y_{t+1}‖, then the sum of ‖Y_i‖² over the first
rows i of the runs is finite, and at most M². -/
theorem starts_summable (hL : IsLen α ⊤) {Y : ℕ → ℝ → ℂ} {M : ℝ} (hM : ∀ j, 1 ≤ j → nrm (Y j) ≤ M)
    (h : ∀ t, 1 ≤ t → (row α t).sw → gapSum α t Y ≤ 1/2 * (nrm (Y t) * nrm (Y (t+1)))) :
    Summable (fun j => if Starts α j then nrm (Y (j+1)) ^ 2 else 0) ∧
      ∑' j, (if Starts α j then nrm (Y (j+1)) ^ 2 else 0) ≤ M ^ 2 := by
  have hM0 : 0 ≤ M := (nrm_nonneg _).trans (hM 1 le_rfl)
  have hS0 : ∀ j, 0 ≤ (if Starts α j then nrm (Y (j+1)) ^ 2 else 0) := fun j => by split_ifs <;> positivity
  have hb : ∀ n, ∑ j ∈ Finset.range n, (if Starts α j then nrm (Y (j+1)) ^ 2 else 0) ≤ M ^ 2 := fun n => by
    obtain ⟨t, h2, h3⟩ := hL.isInf.exists_sw hL.pos hL.le_half (max n 1)
    have h4 := (gapSum_mono (α := α) Y ((le_max_left n 1).trans h2)).trans (h t ((le_max_right n 1).trans h2) h3)
    have h5 : nrm (Y t) * nrm (Y (t+1)) ≤ M * M :=
      mul_le_mul (hM t ((le_max_right n 1).trans h2)) (hM (t+1) (by omega)) (nrm_nonneg _) hM0
    change gapSum α n Y ≤ _ at h4
    unfold gapSum at h4
    have h6 : ∑ j ∈ Finset.range n, (if Starts α j then nrm (Y (j+1)) ^ 2 else 0) ≤
        ∑ j ∈ Finset.range n, (if Starts α j then nrm (Y (j+1)) ^ 2 else (nrm (Y j) - nrm (Y (j+1))) ^ 2) :=
      Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, sq_nonneg _]
    rw [sq]; linarith
  exact ⟨summable_of_sum_range_le hS0 hb, Real.tsum_le_of_sum_range_le hS0 hb⟩

/-! ### The two rows after an interchange -/

/-- **The lengths after an interchange** (08_easyplane.tex:457-458): with D = u_t + v_t the next pair is (v_t, D) and the pair
after it is (v_t + D, D) or its reverse. -/
theorem after_switch (h : α ≤ 1/2) {t : ℕ} (hs : (row α t).sw) :
    ((row α (t+1)).u = (row α t).v ∧ (row α (t+1)).v = (row α t).u + (row α t).v) ∧
      (((row α (t+2)).u = (row α t).v + ((row α t).u + (row α t).v) ∧ (row α (t+2)).v = (row α t).u + (row α t).v) ∨
        ((row α (t+2)).u = (row α t).u + (row α t).v ∧
          (row α (t+2)).v = (row α t).v + ((row α t).u + (row α t).v))) := by
  have r1 : row α (t+1) = _ := (row_succ h t).trans (Step.next_sw _ hs.2)
  have u1 : (row α (t+1)).u = (row α t).v := by rw [r1]
  have v1 : (row α (t+1)).v = (row α t).u + (row α t).v := by rw [r1]
  refine ⟨⟨u1, v1⟩, ?_⟩
  rw [show t + 2 = t + 1 + 1 from rfl, row_succ h (t+1)]
  by_cases hs2 : (row α (t+1)).d < (row α (t+1)).c
  · right; rw [Step.next_sw _ hs2]; simp only [u1, v1, and_self]
  · left; rw [Step.next_not _ hs2]; simp only [u1, v1, and_self]

theorem after_switch_le (h : α ≤ 1/2) {t : ℕ} (hs : (row α t).sw) {i : ℕ} (hi : i = t+1 ∨ i = t+2) :
    (row α i).u + (row α i).v ≤ 3 * (row α i).v := by
  obtain ⟨⟨a1, a2⟩, h3⟩ := after_switch h hs
  rcases hi with rfl | rfl
  · rw [a1, a2]; omega
  · rcases h3 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [b1, b2] <;> omega

/-- **The reference fillings of the two rows after an interchange are at least 1/9 at z = 0** (08_easyplane.tex:458-459). -/
theorem ref_filling_ninth (h : α ≤ 1/2) {t : ℕ} (hs : (row α t).sw) {i : ℕ} (hi : i = t+1 ∨ i = t+2)
    (hd : (row α i).d ≠ 0) : 1/9 ≤ (1 + Real.exp (lP0 α 0 i))⁻¹ := by
  have h1 : 1 ≤ i := by omega
  have hv : (0:ℝ) < (row α i).v := by exact_mod_cast v_pos α i
  rw [one_add_exp_lP0 α 0 h1 hd, chi_zero_field, chi_zero_field, one_div]
  have h3 : (((row α i).u + (row α i).v : ℕ):ℝ) / (row α i).v ≤ 3 := by
    rw [div_le_iff₀ hv]; exact_mod_cast after_switch_le h hs hi
  have h4 : 0 < (((row α i).u + (row α i).v : ℕ):ℝ) / (row α i).v := by
    have := u_pos α i h1
    positivity
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- **The masses of the holes at z = 0 after an interchange** (08_easyplane.tex:459-462): there is a constant C such that for
every run end t one has ∫H_{i-1} ≤ 2 ∫T_i ≤ C ∫ρ_i for i = t+1, t+2, and the left side of (4.38) is at most C times the sum of
the weighted masses u_i ∫ρ_i of these two rows. -/
theorem switch_hole_mass (hL : IsLen α ⊤) (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t, (row α t).sw →
    (∀ i, i = t+1 ∨ i = t+2 → ∫ x, (hole α b 0 (i-1)).fn x ≤ 2 * ∫ x, (tot α b 0 i).fn x ∧
      2 * ∫ x, (tot α b 0 i).fn x ≤ C * ∫ x, rhoE ⊤ α b 0 i x) ∧
    (row α t).v * (∫ x, (hole α b 0 t).fn x) + (row α t).u * ∫ x, (hole α b 0 (t+1)).fn x ≤
      C * ((row α (t+1)).u * (∫ x, rhoE ⊤ α b 0 (t+1) x) + (row α (t+2)).u * ∫ x, rhoE ⊤ α b 0 (t+2) x) := by
  have h0 := hL.pos
  have h := hL.le_half
  set D := 4 * π * Real.sin (π * α) * |b| * bdC α with hDd
  refine ⟨18 * Real.exp D, by positivity, fun t hs => ?_⟩
  have key : ∀ i, i = t+1 ∨ i = t+2 → ∫ x, (hole α b 0 (i-1)).fn x ≤ 2 * ∫ x, (tot α b 0 i).fn x ∧
      2 * ∫ x, (tot α b 0 i).fn x ≤ 18 * Real.exp D * ∫ x, rhoE ⊤ α b 0 i x := fun i hi => by
    have h1 : 1 ≤ i := by omega
    refine ⟨hole_mass_le hL b 0 h1 le_top, ?_⟩
    have h3 : ∫ x, (tot α b 0 i).fn x ≤ 9 * Real.exp D * ∫ x, rhoE ⊤ α b 0 i x := by
      rw [← integral_const_mul]
      refine integral_mono (tot α b 0 i).integrable (((eqComp hL b 0).int_ρ i h1 le_top).const_mul _) fun x => ?_
      have h5 := mul_le_mul_of_nonneg_left (fill_ge hL b (dev_norm h0 h b 0 i) h1 (after_switch_le h hs hi) x)
        (tot_nonneg h0 h b 0 i x)
      change (tot α b 0 i).fn x ≤ 9 * Real.exp D * ((tot α b 0 i).fn x * thE ⊤ α b 0 i x)
      linarith
    linarith
  refine ⟨key, ?_⟩
  obtain ⟨k1, k2⟩ := key (t+1) (Or.inl rfl)
  obtain ⟨m1, m2⟩ := key (t+2) (Or.inr rfl)
  rw [Nat.add_sub_cancel] at k1
  rw [show t + 2 - 1 = t + 1 from rfl] at m1
  obtain ⟨⟨a1, a2⟩, h3⟩ := after_switch h hs
  have hu : ((row α t).u:ℝ) ≤ (row α (t+2)).u := by
    have : (row α t).u ≤ (row α (t+2)).u := by rcases h3 with ⟨b1, -⟩ | ⟨b1, -⟩ <;> rw [b1] <;> omega
    exact_mod_cast this
  have p2 : 0 ≤ ∫ x, rhoE ⊤ α b 0 (t+2) x := (eqComp hL b 0).ρ_nonneg (by omega) le_top
  have q1 := mul_le_mul_of_nonneg_left (k1.trans k2) (Nat.cast_nonneg (α := ℝ) (row α t).v)
  have q2 := mul_le_mul_of_nonneg_left (m1.trans m2) (Nat.cast_nonneg (α := ℝ) (row α t).u)
  have q3 := mul_le_mul_of_nonneg_right hu (mul_nonneg (by positivity : 0 ≤ 18 * Real.exp D) p2)
  rw [a1]
  calc _ ≤ ((row α t).v:ℝ) * (18 * Real.exp D * ∫ x, rhoE ⊤ α b 0 (t+1) x) +
        (row α (t+2)).u * (18 * Real.exp D * ∫ x, rhoE ⊤ α b 0 (t+2) x) := add_le_add q1 (q2.trans q3)
    _ = _ := by ring

#print axioms Competitor.bounded
#print axioms starts_summable
#print axioms after_switch
#print axioms ref_filling_ninth
#print axioms switch_hole_mass
end XXZ.AnnalsGibbs.TBA.Plane
end
