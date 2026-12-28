import AnnalsGibbs.ClaudeTBAMainI

/-!
From the laws conditioned on N = M_L to the full Gibbs law, and the thermodynamic limits of both laws, for the chain of
`ClaudeTBAMainI`: the concentration of N/L and of the energy per site, the free energy of a sector, the number of roots, and the
passage of the root limits (14_limits.tex, l. 1-32).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ProbabilityTheory

namespace XXZ.AnnalsGibbs.TBA.Main

/-! ### The thermodynamic limits -/

theorem turn_turn (neg : Bool) (b : ℝ) : turn neg (turn neg b) = b := by cases neg <;> simp [turn]

theorem turn_mul (neg : Bool) (a b : ℝ) : turn neg a * turn neg b = a * b := by cases neg <;> simp [turn]

theorem deriv_turn (neg : Bool) {f : ℝ → ℝ} {d b : ℝ} (h : HasDerivAt f (-d) b) :
    HasDerivAt (fun b => f (turn neg b)) (-(turn neg d)) (turn neg b) := by
  cases neg
  · exact h
  · have h1 : HasDerivAt f (-d) (-(-b)) := by rwa [neg_neg]
    have h2 := h1.comp (-b) (hasDerivAt_neg (-b))
    simpa [turn, Function.comp_def] using h2

theorem real_to_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Q : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (Q n)]
    {G : ∀ n, Set (Ω n)} {c : ℝ} (hc : 0 < c) (h : ∀ᶠ n in atTop, (Q n).real (G n) ≤ 2 * Real.exp (-(c * (n+2 : ℕ)))) :
    Tendsto (fun n => Q n (G n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (Q n).real (G n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (Chain.exp_len hc 2)
      (Eventually.of_forall fun n => measureReal_nonneg) h
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  exact h2.congr fun n => ENNReal.ofReal_toReal (measure_ne_top _ _)

section Limits
variable {J h Δ : ℝ} {e : Boundary} {neg : Bool} {P : ℝ → ℝ → ℝ}

theorem pressure_lib (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h Δ e (turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (P b z)))
    (b z : ℝ) : Tendsto (Chain.freeE J h e.hm e.hp e.ang e.per Δ b z) atTop (𝓝 (P (turn neg b) z)) := by
  have h1 := hP (turn neg b) z
  rw [turn_turn] at h1
  exact h1.congr fun n => by rw [partZ_eq]; rfl

variable (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h Δ e (turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (P b z)))
  (B : ∀ n, JointBasis J h Δ e n) {b z en ν : ℝ}
  (hb : HasDerivAt (fun b => P b z) (-en) b) (hz : HasDerivAt (fun z => P b z) (ν - 1/2) z)
include hP hb hz

/-- Under the full Gibbs law N/L → ν and E/L → ±e in probability. -/
theorem gibbs_limits : (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ε ≤ |(B n).E i / (n+2 : ℕ) - turn neg en|}) atTop (𝓝 0) := by
  have h1 := (Chain.gibbs_concentration (P := fun b z => P (turn neg b) z) (pressure_lib hP) (fun n => (B n).toLib)
    (b := turn neg b) (deriv_turn neg hb) (by simpa only [turn_turn] using hz)).1
  have e1 : 1/2 + (ν - 1/2) = ν := by ring
  rw [e1] at h1
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨c, c0, hc⟩ := h1 ε hε
    refine real_to_zero c0 (hc.mono fun n hn => ?_)
    rw [(B n).gibbs_eq]; exact hn.1
  · obtain ⟨c, c0, hc⟩ := h1 ε hε
    refine real_to_zero c0 (hc.mono fun n hn => ?_)
    rw [(B n).gibbs_eq]; exact hn.2

/-- The free energy of the sector N = M_L, M_L/L → ν, and E/L → ±e in probability under the conditioned law. -/
theorem sector_limits (h0 : 0 < ν) (h1 : ν < 1) {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) :
    Tendsto (fun n => Real.log (sectorTr J h Δ e (turn neg b) n (M n)) / (n+2 : ℕ)) atTop (𝓝 (P b z - z * (ν - 1/2))) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (B n).sector (turn neg b) z (M n) {i | ε ≤ |(B n).E i / (n+2 : ℕ) - turn neg en|}) atTop (𝓝 0) := by
  have h2 := Chain.sector_law (fun n => (B n).toLib) (P := fun b z => P (turn neg b) z) (pressure_lib hP) (b := turn neg b)
    (deriv_turn neg hb) (by simpa only [turn_turn] using hz) h0 h1 hM (S := P b z + b * en - z * (ν - 1/2))
    (by rw [turn_turn, turn_mul]; ring)
  refine ⟨?_, fun ε hε => ?_⟩
  · have h3 := h2.free
    rw [turn_mul, show P b z + b * en - z * (ν - 1/2) - b * en = P b z - z * (ν - 1/2) by ring] at h3
    exact h3.congr fun n => by rw [sectorTr_eq]
  · obtain ⟨c, c0, hc⟩ := h2.energy ε hε
    have : ∀ n, IsFiniteMeasure ((B n).sector (turn neg b) z (M n)) := fun n => by rw [(B n).sector_eq]; infer_instance
    refine real_to_zero c0 (hc.mono fun n hn => ?_)
    rw [(B n).sector_eq]; exact hn

end Limits

/-! ### The number of roots -/

/-- There is a sequence 0 ≤ M_L ≤ L with M_L/L → ν. -/
theorem exists_sequence {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) :
    ∃ M : ℕ → ℕ, (∀ n, M n ≤ n+2) ∧ Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) :=
  ⟨fun n => ⌊ν * (n+2 : ℕ)⌋₊, fun n => Nat.floor_le_of_le (by push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]),
    (tendsto_nat_floor_mul_div_atTop h0.le).comp Chain.len_atTop⟩

section Sequences
variable {J h Δ : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h Δ e n) {b z ν : ℝ}

theorem sector_event {n m : ℕ} {G : Set (Spins (n+2))} (hG : ∀ i ∈ G, (B n).M i ≠ m) : (B n).sector b z m G = 0 := by
  unfold JointBasis.sector
  rw [ProbabilityTheory.cond_apply (Set.toFinite _).measurableSet]
  have h1 : {i | (B n).M i = m} ∩ G = ∅ := by
    ext i; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun h2 h3 => hG i h3 h2
  rw [h1, measure_empty, mul_zero]

/-- If M_L/L → ν ≤ 1/2, the number of minority spins divided by L tends to ν. -/
theorem minority_limit {M : ℕ → ℕ} (hle : ∀ n, M n ≤ n+2) (h1 : ν ≤ 1/2)
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) :
    Tendsto (fun n => ((min (M n) (n+2 - M n) : ℕ) : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) := by
  have h2 := hM.min (hM.const_sub 1)
  rw [min_eq_left (by linarith : ν ≤ 1 - ν)] at h2
  refine h2.congr fun n => ?_
  have h3 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  rw [Nat.cast_min, Nat.cast_sub (hle n), ← min_div_div_right h3.le, sub_div, div_self h3.ne']

/-- Under the law conditioned on N = M_L the number of the roots, r min(M_L, L - M_L), is rνL + o(L). -/
theorem rootNumber_sector (J' : ℝ) (neg : Bool) {M : ℕ → ℕ} (hle : ∀ n, M n ≤ n+2) (h1 : ν ≤ 1/2)
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) :
    Regime.RootNumber (fun n => (B n).sector b z (M n)) (e.conv J' neg M) (fun n i => e.r * (B n).minority i) ν := by
  intro ε hε
  have h2 := (minority_limit hle h1 hM).eventually (Metric.ball_mem_nhds ν hε)
  refine tendsto_const_nhds.congr' (h2.mono fun n hn => (sector_event B fun i hi h3 => ?_).symm)
  have hr : (0:ℝ) < e.r := by cases e <;> norm_num [Boundary.r]
  have h4 : ((e.r * (B n).minority i : ℕ) : ℝ) / ((e.conv J' neg M).r * (n+2) : ℕ) =
      ((min (M n) (n+2 - M n) : ℕ) : ℝ) / (n+2 : ℕ) := by
    unfold JointBasis.minority
    rw [h3, e.conv_r, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hr.ne']
  have h5 : ε ≤ |((e.r * (B n).minority i : ℕ) : ℝ) / ((e.conv J' neg M).r * (n+2) : ℕ) - ν| := hi
  rw [h4] at h5
  rw [Real.dist_eq] at hn
  linarith

/-! ### From the sectors to the full ensemble -/

/-- 14_limits.tex, l. 2-10, and for a family of events G_k also l. 12-22: if N/L → ν in probability and for every sequence of
sectors M_L/L → ν there is a k such that G_k has a vanishing probability, then for some k the event G_k has a vanishing
probability in the full ensemble. -/
theorem full_of_sectors
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
    (h0 : 0 ≤ ν) (h1 : ν < 1) {G : ℕ → ∀ n, Set (Spins (n+2))}
    (hG : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∃ k, Tendsto (fun n => (B n).sector b z (M n) (G k n)) atTop (𝓝 0)) :
    ∃ k, Tendsto (fun n => (B n).gibbs b z (G k n)) atTop (𝓝 0) := by
  refine Chain.mixture_exponent (fun n => (B n).gibbs b z) (N := fun n => (B n).M) (fun n => measurable_of_finite _)
    Chain.len_atTop hc h0 fun M hM => ?_
  have h2 : ∀ᶠ n in atTop, min (M n) (n+2) = M n := by
    filter_upwards [hM.eventually (gt_mem_nhds h1)] with n hn
    rw [div_lt_one (by positivity)] at hn
    exact min_eq_left (by exact_mod_cast hn.le)
  obtain ⟨k, hk⟩ := hG (fun n => min (M n) (n+2)) (fun n => min_le_right _ _)
    (hM.congr' (h2.mono fun n hn => by simp only [hn]))
  exact ⟨k, hk.congr' (h2.mono fun n hn => by simp only [hn]; rfl)⟩

variable {R : Regime} {d : ∀ n, Spins (n+2) → ℕ} {w : ∀ n i, Fin (d n i) → ℂ ⊕ R.E} {μ : Measure ℂ} {e₀ : Bdry}

/-- Theorem A(i) for all sequences of sectors gives Theorem A(i) for the full Gibbs law. -/
theorem rootsConverge_full
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
    (h0 : 0 ≤ ν) (h1 : ν < 1)
    (hG : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∃ e' : Bdry, e'.r = e₀.r ∧ R.RootsConverge (fun n => (B n).sector b z (M n)) e' w μ) :
    R.RootsConverge (fun n => (B n).gibbs b z) e₀ w μ where
  weak F hF hb hp ε hε := by
    obtain ⟨-, h2⟩ := full_of_sectors B hc h0 h1 (G := fun _ n => {ω | ε ≤
      |∫ x, F x ∂(R.rootMeasure (e₀.r * (n+2)) (w n ω)) - ∫ x, F x ∂μ|}) fun M h2 h3 => by
        obtain ⟨e', h4, h5⟩ := hG M h2 h3
        refine ⟨0, ?_⟩
        rw [← h4]; exact h5.weak F hF hb hp ε hε
    exact h2
  ends ε hε := by
    obtain ⟨-, h2⟩ := full_of_sectors B hc h0 h1 (G := fun _ n =>
      {ω | ε ≤ ({i | ∃ a, w n ω i = .inr a}.ncard : ℝ) / (e₀.r * (n+2) : ℕ)}) fun M h2 h3 => by
        obtain ⟨e', h4, h5⟩ := hG M h2 h3
        refine ⟨0, ?_⟩
        rw [← h4]; exact h5.ends ε hε
    exact h2

end Sequences

#print axioms gibbs_limits
#print axioms sector_limits
#print axioms rootsConverge_full
end XXZ.AnnalsGibbs.TBA.Main
end
