import Mathlib.Probability.ConditionalProbability
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
From fixed sectors to the full ensemble (14_limits.tex, lines 5-23).  Let N/L tend to ν in probability.  If the
conditional probability of failure given N = M_L tends to zero for every sequence M_L/L → ν, then the probability of
failure tends to zero.  The same holds with an exponent: if each such sequence has some positive exponent, then one
positive exponent serves for the whole ensemble.  The exponents are 1/(k+1), and the failure events decrease with k.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain

section One
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {N : Ω → ℕ} (hN : Measurable N)

include hN in
/-- Decomposition over the sectors in a window: the worst sector bounds the probability. -/
theorem window_bound {W : Set ℕ} {G : Set Ω} {δ : ℝ≥0∞} (h : ∀ m ∈ W, P[|N ⁻¹' {m}] G ≤ δ) :
    P G ≤ P (N ⁻¹' W)ᶜ + δ := by
  have h1 : G ⊆ (N ⁻¹' W)ᶜ ∪ ⋃ m : W, (N ⁻¹' {(m:ℕ)} ∩ G) := fun ω hω => by
    by_cases hw : N ω ∈ W
    · exact Or.inr (mem_iUnion.2 ⟨⟨N ω, hw⟩, rfl, hω⟩)
    · exact Or.inl hw
  refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_iUnion_le _).trans ?_)))
  have h2 : ∀ m : W, P (N ⁻¹' {(m:ℕ)} ∩ G) ≤ δ * P (N ⁻¹' {(m:ℕ)}) := fun m => by
    rw [← cond_mul_eq_inter (hN (measurableSet_singleton _))]
    exact mul_le_mul_left (h m m.2) _
  refine (tsum_le_tsum h2).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (a := δ) (b := _) (c := 1) ?_ |>.trans (mul_one δ).le)
  rw [← measure_iUnion (fun a b hab => Disjoint.preimage _ (by
    rw [disjoint_singleton]; exact fun h => hab (Subtype.ext h))) fun m => hN (measurableSet_singleton _)]
  exact prob_le_one

end One

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]
  {N : ∀ L, Ω L → ℕ} (hN : ∀ L, Measurable (N L)) {ν : ℝ} {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop)
  (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(N L ω : ℝ) / ℓ L - ν|}) atTop (𝓝 0))

include hN hℓ hc in
/-- **From fixed sectors to the full ensemble, with a common exponent.**  ℓ is the length of the chain with the number L. -/
theorem mixture_exponent (hν : 0 ≤ ν) {G : ℕ → ∀ L, Set (Ω L)}
    (hs : ∀ m : ℕ → ℕ, Tendsto (fun L => (m L : ℝ) / ℓ L) atTop (𝓝 ν) →
      ∃ k, Tendsto (fun L => (P L)[|N L ⁻¹' {m L}] (G k L)) atTop (𝓝 0)) :
    ∃ k, Tendsto (fun L => P L (G k L)) atTop (𝓝 0) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ᶠ L in atTop, δ < P L (G k L) := fun k => by
    have h := hcon k
    rw [ENNReal.tendsto_nhds_zero] at h
    push Not at h
    obtain ⟨δ, h2, h3⟩ := h
    exact ⟨δ, h2, h3⟩
  choose δ hδ hf using h1
  -- infinitely often a sector close to ν with a large conditional probability
  have h2 : ∀ i : ℕ, ∃ᶠ L : ℕ in atTop, ∃ m : ℕ, |(m:ℝ) / ℓ L - ν| < 1 / ((i:ℝ) + 1) ∧
      δ (Nat.unpair i).1 / 2 < (P L)[|N L ⁻¹' {m}] (G (Nat.unpair i).1 L) := by
    intro i
    have hi : (0:ℝ) < 1 / ((i:ℝ) + 1) := by positivity
    have h3 := ENNReal.tendsto_nhds_zero.1 (hc _ hi) (δ (Nat.unpair i).1 / 2) (ENNReal.half_pos (hδ _).ne')
    refine ((hf (Nat.unpair i).1).and_eventually h3).mono fun L hL => ?_
    by_contra hno
    push Not at hno
    have h4 := window_bound (P L) (hN L) (W := {m : ℕ | |(m:ℝ) / ℓ L - ν| < 1 / ((i:ℝ) + 1)}) (G := G (Nat.unpair i).1 L)
      (δ := δ (Nat.unpair i).1 / 2) fun m hm => hno m hm
    have h5 : (N L ⁻¹' {m : ℕ | |(m:ℝ) / ℓ L - ν| < 1 / ((i:ℝ) + 1)})ᶜ = {ω | 1 / ((i:ℝ) + 1) ≤ |(N L ω : ℝ) / ℓ L - ν|} := by
      ext ω
      change ¬ |(N L ω : ℝ) / ℓ L - ν| < 1 / ((i:ℝ) + 1) ↔ 1 / ((i:ℝ) + 1) ≤ |(N L ω : ℝ) / ℓ L - ν|
      exact not_lt
    rw [h5] at h4
    have h6 := h4.trans (add_le_add hL.2 le_rfl)
    rw [ENNReal.add_halves] at h6
    exact absurd hL.1 (not_lt.2 h6)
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
      refine (hm1 i).trans (lt_of_le_of_lt ?_ hI)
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
  have h4 := ENNReal.tendsto_nhds_zero.1 (hk.comp hφ.tendsto_atTop) (δ k / 2) (ENNReal.half_pos (hδ k).ne')
  obtain ⟨I, hI⟩ := eventually_atTop.1 h4
  have h5 := hI (Nat.pair k I) (Nat.right_le_pair k I)
  have h6 := hm2 (Nat.pair k I)
  rw [Nat.unpair_pair] at h6
  change (P (φ (Nat.pair k I)))[|N (φ (Nat.pair k I)) ⁻¹' {M (φ (Nat.pair k I))}] (G k (φ (Nat.pair k I))) ≤ _ at h5
  rw [hMφ] at h5
  exact absurd h6 (not_lt.2 h5)

include hN hℓ hc in
/-- **From fixed sectors to the full ensemble.** -/
theorem mixture (hν : 0 ≤ ν) {F : ∀ L, Set (Ω L)}
    (hs : ∀ m : ℕ → ℕ, Tendsto (fun L => (m L : ℝ) / ℓ L) atTop (𝓝 ν) →
      Tendsto (fun L => (P L)[|N L ⁻¹' {m L}] (F L)) atTop (𝓝 0)) :
    Tendsto (fun L => P L (F L)) atTop (𝓝 0) := by
  obtain ⟨_, h⟩ := mixture_exponent P hN hℓ hc hν (G := fun _ => F) fun m hm => ⟨0, hs m hm⟩
  exact h

#print axioms mixture_exponent
#print axioms mixture

end XXZ.AnnalsGibbs.TBA.Chain
