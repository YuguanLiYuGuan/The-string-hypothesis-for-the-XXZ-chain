import AnnalsGibbs.ClaudeTBASecE

/-!
A common exponent throughout the shrinking density window (14_limits.tex, l. 12-22).  Let the conditional probability of failure
given N = M_L tend to zero with some exponent 1/k for every sequence M_L/L → ν.  Then one exponent serves for all sectors near ν
at once: the largest conditional probability of failure in every window |m/L - ν| ≤ w_L, w_L → 0, tends to zero, and with the same
exponent the probability of failure in the full ensemble tends to zero.  Otherwise for each k a worst sector violates the bound at
infinitely many lengths, and one sequence of sectors that visits every k infinitely often contradicts the hypothesis.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain

section Window
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) {N : ∀ L, Ω L → ℕ} {ν : ℝ} {ℓ : ℕ → ℝ}

/-- **A common exponent throughout the shrinking window** (14_limits.tex, l. 12-22).  If for every sequence m_L/ℓ_L → ν one of
the events G_k has a conditional probability tending to zero, then one k serves for all sectors near ν at once: for every δ > 0
there is κ > 0 such that P(G_k | N = m) ≤ δ for all large L and all m with |m/ℓ_L - ν| ≤ κ. -/
theorem window_uniform (hℓ : Tendsto ℓ atTop atTop) (hν : 0 ≤ ν) {G : ℕ → ∀ L, Set (Ω L)}
    (hs : ∀ m : ℕ → ℕ, Tendsto (fun L => (m L : ℝ) / ℓ L) atTop (𝓝 ν) →
      ∃ k, Tendsto (fun L => (P L)[|N L ⁻¹' {m L}] (G k L)) atTop (𝓝 0)) :
    ∃ k, ∀ δ : ℝ≥0∞, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L in atTop, ∀ m : ℕ, |(m:ℝ) / ℓ L - ν| ≤ κ →
      (P L)[|N L ⁻¹' {m}] (G k L) ≤ δ := by
  by_contra hcon
  push Not at hcon
  choose δ hδ hf using hcon
  -- infinitely often a sector close to ν with a large conditional probability
  have h2 : ∀ i : ℕ, ∃ᶠ L : ℕ in atTop, ∃ m : ℕ, |(m:ℝ) / ℓ L - ν| ≤ 1 / ((i:ℝ) + 1) ∧
      δ (Nat.unpair i).1 < (P L)[|N L ⁻¹' {m}] (G (Nat.unpair i).1 L) := fun i => hf _ _ (by positivity)
  obtain ⟨φ, hφ, h3⟩ := extraction_forall_of_frequently h2
  choose m hm1 hm2 using h3
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, M = fun L => if h : ∃ i, φ i = L then m h.choose else ⌊ν * ℓ L⌋₊ := ⟨_, rfl⟩
  have hMφ : ∀ i, M (φ i) = m i := fun i => by
    have h : ∃ i', φ i' = φ i := ⟨i, rfl⟩
    rw [hM]; change (if h : ∃ i', φ i' = φ i then m h.choose else _) = _
    rw [dite_eq_left h, hφ.injective h.choose_spec]
  have hT : Tendsto (fun L => (M L : ℝ) / ℓ L) atTop (𝓝 ν) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨I, hI⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop (φ I), hℓ.eventually_gt_atTop (1 / ε), hℓ.eventually_gt_atTop 0] with L hL hL2 hL0
    rw [Real.dist_eq]
    by_cases h : ∃ i, φ i = L
    · obtain ⟨i, rfl⟩ := h
      rw [hMφ]
      have hi : I ≤ i := hφ.le_iff_le.1 hL
      refine (hm1 i).trans_lt (lt_of_le_of_lt ?_ hI)
      have : (I:ℝ) ≤ i := by exact_mod_cast hi
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have e : M L = ⌊ν * ℓ L⌋₊ := by rw [hM]; exact dite_eq_right h
      have h4 := Nat.floor_le (mul_nonneg hν hL0.le)
      have h5 := Nat.lt_floor_add_one (ν * ℓ L)
      rw [e, abs_sub_lt_iff]
      have h6 : 1 < ε * ℓ L := by rwa [div_lt_iff₀ hε, mul_comm] at hL2
      constructor
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hL0]; nlinarith
      · rw [sub_lt_comm, lt_div_iff₀ hL0]; nlinarith
  obtain ⟨k, hk⟩ := hs M hT
  have h4 := ENNReal.tendsto_nhds_zero.1 (hk.comp hφ.tendsto_atTop) (δ k) (hδ k)
  obtain ⟨I, hI⟩ := eventually_atTop.1 h4
  have h5 := hI (Nat.pair k I) (Nat.right_le_pair k I)
  have h6 := hm2 (Nat.pair k I)
  rw [Nat.unpair_pair] at h6
  change (P (φ (Nat.pair k I)))[|N (φ (Nat.pair k I)) ⁻¹' {M (φ (Nat.pair k I))}] (G k (φ (Nat.pair k I))) ≤ _ at h5
  rw [hMφ] at h5
  exact absurd h6 (not_lt.2 h5)

/-- The same for a given window |m/ℓ_L - ν| ≤ w_L, w_L → 0: the largest conditional probability of failure in it tends to
zero. -/
theorem window_exponent (hℓ : Tendsto ℓ atTop atTop) (hν : 0 ≤ ν) {G : ℕ → ∀ L, Set (Ω L)}
    (hs : ∀ m : ℕ → ℕ, Tendsto (fun L => (m L : ℝ) / ℓ L) atTop (𝓝 ν) →
      ∃ k, Tendsto (fun L => (P L)[|N L ⁻¹' {m L}] (G k L)) atTop (𝓝 0)) :
    ∃ k, ∀ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) →
      Tendsto (fun L => ⨆ m : {m : ℕ // |(m:ℝ) / ℓ L - ν| ≤ w L}, (P L)[|N L ⁻¹' {(m:ℕ)}] (G k L)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := window_uniform P hℓ hν hs
  refine ⟨k, fun w hw => ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_⟩
  obtain ⟨κ, h1, h2⟩ := hk δ hδ
  filter_upwards [h2, hw.eventually (gt_mem_nhds h1)] with L h3 h4
  exact iSup_le fun m => h3 m (m.2.trans h4.le)

/-- From a bound that is uniform over the sectors near ν to the full ensemble. -/
theorem full_of_window [∀ L, IsProbabilityMeasure (P L)] (hN : ∀ L, Measurable (N L))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(N L ω : ℝ) / ℓ L - ν|}) atTop (𝓝 0)) {G : ∀ L, Set (Ω L)}
    (hG : ∀ δ : ℝ≥0∞, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L in atTop, ∀ m : ℕ, |(m:ℝ) / ℓ L - ν| ≤ κ →
      (P L)[|N L ⁻¹' {m}] (G L) ≤ δ) : Tendsto (fun L => P L (G L)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨κ, h1, h2⟩ := hG (δ/2) (ENNReal.half_pos hδ.ne')
  filter_upwards [h2, ENNReal.tendsto_nhds_zero.1 (hc κ h1) (δ/2) (ENNReal.half_pos hδ.ne')] with L h3 h4
  have h5 := window_bound (P L) (hN L) (W := {m : ℕ | |(m:ℝ) / ℓ L - ν| < κ}) (G := G L) (δ := δ/2)
    fun m hm => h3 m (le_of_lt hm)
  have h6 : (N L ⁻¹' {m : ℕ | |(m:ℝ) / ℓ L - ν| < κ})ᶜ = {ω | κ ≤ |(N L ω : ℝ) / ℓ L - ν|} := by
    ext ω
    change ¬ |(N L ω : ℝ) / ℓ L - ν| < κ ↔ κ ≤ |(N L ω : ℝ) / ℓ L - ν|
    exact not_lt
  rw [h6] at h5
  exact h5.trans ((add_le_add h4 le_rfl).trans (ENNReal.add_halves δ).le)

end Window

section Chain
variable {J h hL hR Δ φ : ℝ} {per : Bool} (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n))

/-- **One exponent for all sectors of the shrinking window and for the full ensemble** (14_limits.tex, l. 12-22).  For every
sequence M_L/L → ν let one of the events F_k have a conditional probability tending to zero.  Then there is one k such that
 (1) for every δ > 0 there is κ > 0 with P(F_k | N = m) ≤ δ for all large L and all m with |m/L - ν| ≤ κ;
 (2) for every w_L → 0 the largest P(F_k | N = m) in the window |m/L - ν| ≤ w_L tends to zero;
 (3) P(F_k) → 0 in the full ensemble at every (b,z) at which N/L tends to ν in probability. -/
theorem sectors_uniform {b ν : ℝ} (h0 : 0 ≤ ν) {F : ℕ → ∀ n, Set (Conf (n+2))}
    (hF : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∃ k, Tendsto (fun n => (B n).secLaw b (M n) (F k n)) atTop (𝓝 0)) :
    ∃ k, (∀ δ : ℝ≥0∞, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, ∀ m : ℕ, |(m:ℝ) / (n+2 : ℕ) - ν| ≤ κ →
        (B n).secLaw b m (F k n) ≤ δ) ∧
      (∀ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) →
        Tendsto (fun n => ⨆ m : {m : ℕ // |(m:ℝ) / (n+2 : ℕ) - ν| ≤ w n}, (B n).secLaw b m (F k n)) atTop (𝓝 0)) ∧
      ∀ z : ℝ, DensityTo B b z ν → Tendsto (fun n => (B n).law b z (F k n)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := window_uniform (fun n => (B n).law b 0) (N := fun n => (B n).M) len_atTop h0 hF
  refine ⟨k, hk, fun w hw => ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_, fun z hN => ?_⟩
  · obtain ⟨κ, h1, h2⟩ := hk δ hδ
    filter_upwards [h2, hw.eventually (gt_mem_nhds h1)] with n h3 h4
    exact iSup_le fun m => h3 m (m.2.trans h4.le)
  · refine full_of_window (fun n => (B n).law b z) (N := fun n => (B n).M) (ℓ := fun n => ((n+2 : ℕ) : ℝ)) (ν := ν)
      (fun n => measurable_of_finite _) hN fun δ hδ => ?_
    obtain ⟨κ, h1, h2⟩ := hk δ hδ
    refine ⟨κ, h1, h2.mono fun n h3 m hm => ?_⟩
    have h4 : (B n).M ⁻¹' {m} = {i | (B n).M i = m} := rfl
    rw [h4, secLaw_eq (B n) b z m]
    exact h3 m hm

end Chain

#print axioms window_uniform
#print axioms window_exponent
#print axioms full_of_window
#print axioms sectors_uniform

end XXZ.AnnalsGibbs.TBA.Chain
end
