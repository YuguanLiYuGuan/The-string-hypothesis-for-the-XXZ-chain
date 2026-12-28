import AnnalsGibbs.ClaudeTBAFrac
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
The number C_L of the roots in the retained strings (14_limits.tex, l. 42-64).

Let the strings be those of Theorem A(ii).  For a type i and a set K of physical centres whose boundary is null the number of the
strings of type i with centre in K, divided by L, converges in probability to γ_i(K) = r ∫_K ρ_i, the limiting measure of the
physical centres.  For finitely many types this gives C_L/L → a = Σ_{i∈I} u_i γ_i(K).  In the proof of Corollary 1.2 the types and
the compact set K are chosen with a > (1-ε/2)ν, and (C_L - (1-ε)M)/L → a - (1-ε)ν > 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction ENNReal NNReal

namespace XXZ.AnnalsGibbs.TBA.Asg
open Raw

/-! ### Sets with a null boundary -/

section Sandwich
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem outer_fun (m : Measure X) [IsFiniteMeasure m] (E : Set X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x ∈ E, g x = 1) ∧ ∫ x, g x ∂m < m.real (closure E) + δ := by
  have hp : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed m (isClosed_closure (s := E)) hp
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top m (closure E))).comp h1
  obtain ⟨n, hn⟩ := (h2.eventually_lt_const (show m.real (closure E) < m.real (closure E) + δ by linarith)).exists
  set f := thickenedIndicator (hp n) (closure E) with hf
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ((f x : ℝ≥0) : ℝ))
    (NNReal.continuous_coe.comp f.continuous) 1 fun x => ?_, fun x => NNReal.coe_nonneg _, fun x hx => ?_, ?_⟩
  · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    have h3 : f x ≤ 1 := thickenedIndicator_le_one (hp n) (closure E) x
    exact_mod_cast h3
  · change ((f x : ℝ≥0) : ℝ) = 1
    rw [hf, thickenedIndicator_one (hp n) (closure E) (subset_closure hx)]
    rfl
  · change ∫ x, ((f x : ℝ≥0) : ℝ) ∂m < _
    rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
    exact hn

/-- A set with a null boundary lies between two bounded continuous functions whose integrals differ from its measure by less than
δ. -/
theorem sandwich (m : Measure X) [IsFiniteMeasure m] {K : Set X} (hK : m (frontier K) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f g : X →ᵇ ℝ, (∀ x, f x ≤ K.indicator 1 x) ∧ (∀ x, K.indicator 1 x ≤ g x) ∧ m.real K - δ < ∫ x, f x ∂m ∧
      ∫ x, g x ∂m < m.real K + δ := by
  obtain ⟨g, g0, g1, g2⟩ := outer_fun m K hδ
  obtain ⟨f, f0, f1, f2⟩ := outer_fun m Kᶜ hδ
  refine ⟨BoundedContinuousFunction.const X 1 - f, g, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · change 1 - f x ≤ _
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      simpa using f0 x
    · rw [indicator_of_notMem hx, f1 x hx]
      simp
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, g1 x hx]
      simp
    · rw [indicator_of_notMem hx]
      exact g0 x
  · have h1 : ∫ x, (BoundedContinuousFunction.const X (1:ℝ) - f) x ∂m = m.real univ - ∫ x, f x ∂m := by
      change ∫ x, ((1:ℝ) - f x) ∂m = _
      rw [integral_sub (integrable_const _) (f.integrable m), integral_const, smul_eq_mul, mul_one]
    have h2 : m.real (closure Kᶜ) = m.real univ - m.real K := by
      rw [closure_compl, measureReal_compl isOpen_interior.measurableSet, measureReal_congr (interior_ae_eq_of_null_frontier hK)]
    rw [h1]
    linarith
  · rwa [measureReal_congr (closure_ae_eq_of_null_frontier hK)] at g2

end Sandwich

/-! ### The strings with centre in a set -/

namespace Strings
variable {X ι : Type*} {len : ι → ℕ} {n : ℕ}

open Classical in
/-- The number of the strings of type i with centre in K. -/
def numOn (S : Strings len X n) (i : ι) (K : Set X) : ℕ := (Finset.univ.filter fun s => S.t s = i ∧ S.c s ∈ K).card

open Classical in
/-- The retained strings: those with type in I and centre in K. -/
def kept (S : Strings len X n) (I : Finset ι) (K : Set X) : Strings len X n :=
  S.sub (Finset.univ.filter fun s => S.t s ∈ I ∧ S.c s ∈ K)

theorem numOn_eq (S : Strings len X n) (i : ι) (K : Set X) : (S.numOn i K : ℝ) = S.sum i (K.indicator 1) := by
  classical
  unfold numOn sum
  rw [← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : S.c s ∈ K
  · rw [ite_eq_left h, indicator_of_mem h]; simp
  · rw [ite_eq_right h, indicator_of_notMem h]; simp

theorem sum_mono (S : Strings len X n) (i : ι) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : S.sum i f ≤ S.sum i g :=
  Finset.sum_le_sum fun s _ => h _

/-- C = Σ_{i∈I} u_i #{s : t_s = i, c_s ∈ K}: each retained centre of type i contributes u_i roots, and the strings use distinct
roots. -/
theorem kept_size (S : Strings len X n) (I : Finset ι) (K : Set X) :
    ((S.kept I K).size : ℝ) = ∑ i ∈ I, (len i : ℝ) * S.numOn i K := by
  classical
  unfold kept
  rw [Strings.sub_size, Nat.cast_sum, Finset.sum_filter]
  have e2 : ∀ i, (len i : ℝ) * S.numOn i K = ∑ s, if S.t s = i then (if S.c s ∈ K then (len i : ℝ) else 0) else 0 := fun i => by
    unfold numOn
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : S.t s = i <;> by_cases h2 : S.c s ∈ K <;> simp [h1, h2]
  simp only [e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq I (S.t s) fun i => if S.c s ∈ K then (len i : ℝ) else 0]
  by_cases h1 : S.t s ∈ I <;> by_cases h2 : S.c s ∈ K <;> simp [h1, h2]

end Strings

/-! ### Convergence of the numbers -/

section Main
variable {X Z ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Z] {Ω : ℕ → Type*}
  [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ} {r : ℕ} {lam : Measure X} {len : ι → ℕ}
  {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X} {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {S : ∀ L ω, Strings len X (n L ω)}

/-- **The number of the strings of type i with centre in K, divided by L, converges in probability to r∫_K ρ_i**, for every
measurable set K of physical centres with a null boundary. -/
theorem CoveredBy.numOn (h : CoveredBy P r lam len hgt ρ G w S) (hD : Dn lam len ρ) {i : ι} (hi : 1 ≤ len i) {K : Set X}
    (hK : MeasurableSet K) (hKG : K ⊆ G) (hK0 : lam (frontier K) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |((S L ω).numOn i K : ℝ) / L - r * ∫ x in K, ρ i x ∂lam|}) atTop (𝓝 0) := by
  let m : Measure X := (lam.restrict G).withDensity fun x => ENNReal.ofReal (ρ i x)
  have : IsFiniteMeasure m := isFiniteMeasure_withDensity_ofReal (hD.int i hi).integrableOn.2
  have h0 : AEMeasurable (fun x => ENNReal.ofReal (ρ i x)) (lam.restrict G) :=
    (hD.int i hi).integrableOn.aemeasurable.ennreal_ofReal
  have e1 : ∀ f : X → ℝ, ∫ x, f x ∂m = ∫ x in G, f x * ρ i x ∂lam := fun f => by
    rw [integral_withDensity_eq_integral_toReal_smul₀ h0 (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hD.nonneg i hi)] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  have e2 : m.real K = ∫ x in K, ρ i x ∂lam := by
    have h1 : ∫ x, K.indicator (1 : X → ℝ) x ∂m = m.real K := by
      rw [integral_indicator_one hK]
    rw [← h1, e1]
    have h2 : ∀ x, K.indicator (1 : X → ℝ) x * ρ i x = K.indicator (ρ i) x := fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, indicator_of_mem hx]; simp
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    simp only [h2]
    rw [setIntegral_indicator hK, inter_eq_self_of_subset_right hKG]
  have h3 : m (frontier K) = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self hK0
  have hδ : 0 < ε / (2 * ((r:ℝ) + 1)) := by positivity
  obtain ⟨f, g, hf, hg, hf2, hg2⟩ := sandwich m h3 hδ
  have hrδ : (r:ℝ) * (ε / (2 * ((r:ℝ) + 1))) ≤ ε / 2 := by
    rw [show (r:ℝ) * (ε / (2 * ((r:ℝ) + 1))) = ε / 2 * ((r:ℝ) / ((r:ℝ) + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have h4 := (h.cen i hi f (ε/2) (by positivity)).add (h.cen i hi g (ε/2) (by positivity))
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le) fun L =>
    (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra h5
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h5
  obtain ⟨h6, h7⟩ := h5
  rw [← e1 f, abs_lt] at h6
  rw [← e1 g, abs_lt] at h7
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have h8 : (S L ω).sum i f / L ≤ ((S L ω).numOn i K : ℝ) / L := by
    rw [Strings.numOn_eq]
    exact div_le_div_of_nonneg_right ((S L ω).sum_mono i hf) hL
  have h9 : ((S L ω).numOn i K : ℝ) / L ≤ (S L ω).sum i g / L := by
    rw [Strings.numOn_eq]
    exact div_le_div_of_nonneg_right ((S L ω).sum_mono i hg) hL
  have h10 := mul_le_mul_of_nonneg_left hf2.le hr0
  have h11 := mul_le_mul_of_nonneg_left hg2.le hr0
  change ε ≤ _ at hω
  refine absurd hω (not_le.2 (abs_lt.2 ⟨?_, ?_⟩))
  · rw [← e2]; nlinarith [h6.1]
  · rw [← e2]; nlinarith [h7.2]

/-- **C_L/L → a in probability** (14_limits.tex, l. 57-60), with C_L the number of the roots in the strings with type in I and
centre in K and a = Σ_{i∈I} u_i γ_i(K), γ_i(K) = r∫_K ρ_i, for a measurable set K of physical centres with a null boundary. -/
theorem CoveredBy.kept (h : CoveredBy P r lam len hgt ρ G w S) (hD : Dn lam len ρ) {I : Finset ι} (hI : ∀ i ∈ I, 1 ≤ len i)
    {K : Set X} (hK : MeasurableSet K) (hKG : K ⊆ G) (hK0 : lam (frontier K) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |(((S L ω).kept I K).size : ℝ) / L - ∑ i ∈ I, (len i : ℝ) * (r * ∫ x in K, ρ i x ∂lam)|})
      atTop (𝓝 0) := by
  set A : ℝ := ∑ i ∈ I, (len i : ℝ) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hδ : 0 < ε / (A + 1) := by positivity
  have h1 : Tendsto (fun L => ∑ i ∈ I, P L {ω | ε / (A + 1) ≤ |((S L ω).numOn i K : ℝ) / L - r * ∫ x in K, ρ i x ∂lam|}) atTop
      (𝓝 (∑ i ∈ I, (0:ℝ≥0∞))) := tendsto_finsetSum I fun i hi => h.numOn hD (hI i hi) hK hKG hK0 hδ
  rw [Finset.sum_const_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun L =>
    (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le I _)
  by_contra h2
  simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_le] at h2
  change ε ≤ _ at hω
  refine absurd hω (not_le.2 ?_)
  have e : (((S L ω).kept I K).size : ℝ) / L - ∑ i ∈ I, (len i : ℝ) * (r * ∫ x in K, ρ i x ∂lam) =
      ∑ i ∈ I, (len i : ℝ) * (((S L ω).numOn i K : ℝ) / L - r * ∫ x in K, ρ i x ∂lam) := by
    rw [Strings.kept_size, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  calc |∑ i ∈ I, (len i : ℝ) * (((S L ω).numOn i K : ℝ) / L - r * ∫ x in K, ρ i x ∂lam)|
      ≤ ∑ i ∈ I, |(len i : ℝ) * (((S L ω).numOn i K : ℝ) / L - r * ∫ x in K, ρ i x ∂lam)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, (len i : ℝ) * (ε / (A + 1)) := Finset.sum_le_sum fun i hi => by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (h2 i hi).le (Nat.cast_nonneg _)
    _ = A * (ε / (A + 1)) := by rw [hA, Finset.sum_mul]
    _ < ε := by
        rw [show A * (ε / (A + 1)) = ε * (A / (A + 1)) by field_simp]
        exact mul_lt_of_lt_one_right hε (by rw [div_lt_one (by positivity)]; linarith)

/-! ### The proof of Corollary 1.2 with C_L -/

/-- Finitely many positive exponents have a common one. -/
theorem common_exponent (I : Finset ι) {T : ι → ℝ → Prop} (hT : ∀ i a b, 0 < a → a ≤ b → T i b → T i a)
    (h : ∀ i ∈ I, ∃ c, 0 < c ∧ T i c) : ∃ c, 0 < c ∧ ∀ i ∈ I, T i c := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i I hi ih =>
    obtain ⟨c, hc, h1⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨c', hc', h2⟩ := h i (Finset.mem_insert_self i I)
    refine ⟨min c c', lt_min hc hc', fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hT _ _ _ (lt_min hc hc') (min_le_right _ _) h2
    · exact hT _ _ _ (lt_min hc hc') (min_le_left _ _) (h1 k hk)

/-- **The retained strings in the proof of Corollary 1.2** (14_limits.tex, l. 42-64).  M = n/r is the number of the physical
roots.  For 0 < ε < 1 there are a finite set I of types, a compact set K ⊂ G∖E of centres with a null boundary and c > 0 such
that a = Σ_{i∈I} u_i γ_i(K) > (1-ε/2)ν and, in probability, C_L/L → a and (C_L - (1-ε)M)/L → a - (1-ε)ν > 0, while with
probability tending to one all retained strings have a deviation at most e^{-cL}. -/
theorem ExpAccurate.retained [LocallyCompactSpace X] [SigmaCompactSpace X] [LocallyConnectedSpace X] [SFinite lam] {E : Set X}
    (h : ExpAccurate P r lam len hgt ρ G E w S) (hr : 0 < r) (hD : Dn lam len ρ) (hG : IsOpen G) (hE : IsClosed E)
    (hE0 : lam E = 0) {ν : ℝ} (hν0 : 0 < ν) (hm : ∀ i, 1 ≤ len i → r * ∫ x in G, ρ i x ∂lam = ∫ x, ρ i x ∂lam)
    (hν : ∑' i, (len i : ℝ) * ∫ x, ρ i x ∂lam = ν)
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (r * L : ℕ) - ν|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ (I : Finset ι) (K : Set X) (c a : ℝ), (∀ i ∈ I, 1 ≤ len i) ∧ IsCompact K ∧
      K ⊆ G \ E ∧ lam (frontier K) = 0 ∧ 0 < c ∧ a = ∑ i ∈ I, (len i : ℝ) * (r * ∫ x in K, ρ i x ∂lam) ∧ (1 - ε/2) * ν < a ∧
      0 < a - (1 - ε) * ν ∧
      (∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | δ ≤ |(((S L ω).kept I K).size : ℝ) / L - a|}) atTop (𝓝 0)) ∧
      (∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | δ ≤
        |((((S L ω).kept I K).size : ℝ) - (1 - ε) * ((n L ω : ℝ) / r)) / L - (a - (1 - ε) * ν)|}) atTop (𝓝 0)) ∧
      Tendsto (fun L => P L {ω | ¬ ((S L ω).kept I K).Near hgt G (w L ω) (Real.exp (-c * L))}) atTop (𝓝 0) := by
  classical
  obtain ⟨I, K₀, K₁, hI, hK0, hK1, hKK, hKG, hlow⟩ := exists_types (r := r) hD hG hE hE0 hm hν (η := ε * ν / 2) (by positivity)
  -- a compact set with a null boundary
  obtain ⟨t, ht, ht2⟩ := hK0.exists_cthickening_subset_open isOpen_interior hKK
  obtain ⟨t', ⟨ht1, ht3⟩, ht4⟩ := exists_null_frontier_thickening lam K₀ ht
  set K : Set X := closure (Metric.thickening t' K₀) with hKdef
  have hKt : K ⊆ interior K₁ := (Metric.closure_thickening_subset_cthickening t' K₀).trans
    ((Metric.cthickening_mono ht3.le K₀).trans ht2)
  have hKc : IsCompact K := hK1.of_isClosed_subset isClosed_closure (hKt.trans interior_subset)
  have hKG' : K ⊆ G \ E := (hKt.trans interior_subset).trans hKG
  have hKf : lam (frontier K) = 0 := measure_mono_null frontier_closure_subset ht4
  have hK0K : K₀ ⊆ K := (Metric.self_subset_thickening ht1 K₀).trans subset_closure
  -- the exponent
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i ∈ I,
      Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))}) atTop (𝓝 0) := by
    refine common_exponent I (T := fun i c => Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))})
      atTop (𝓝 0)) (fun i a b _ hab h3 => ?_) fun i hi => h.compact (hG.sdiff hE) (hI i hi) hKc hKG'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun L => ?_
    refine measure_mono fun ω hω h4 => hω (h4.mono subset_rfl (Real.exp_le_exp.2 ?_))
    have : (0:ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑ i ∈ I, (len i : ℝ) * (r * ∫ x in K, ρ i x ∂lam) := ⟨_, rfl⟩
  have ha1 : (1 - ε/2) * ν < a := by
    have h1 : ∑ i ∈ I, (len i : ℝ) * (r * ∫ x in K₀, ρ i x ∂lam) ≤ a := by
      rw [ha]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
      exact setIntegral_mono_set (hD.int i (hI i hi)).integrableOn (ae_restrict_of_ae (hD.nonneg i (hI i hi)))
        (Eventually.of_forall hK0K)
    linarith
  have hC : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | δ ≤ |(((S L ω).kept I K).size : ℝ) / L - a|}) atTop (𝓝 0) := fun δ hδ => by
    rw [ha]
    exact h.cover.kept hD hI isClosed_closure.measurableSet (hKG'.trans sdiff_subset) hKf hδ
  refine ⟨I, K, c, a, hI, hKc, hKG', hKf, hc0, ha, ha1, by nlinarith, hC, fun δ hδ => ?_, ?_⟩
  · -- the difference with (1-ε)M
    have h1 := (hC (δ/2) (by positivity)).add (hM (δ/2) (by positivity))
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun L =>
      (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra h2
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h2
    change δ ≤ _ at hω
    refine absurd hω (not_le.2 ?_)
    have e : (((((S L ω).kept I K).size : ℝ) - (1 - ε) * ((n L ω : ℝ) / r)) / L - (a - (1 - ε) * ν)) =
        ((((S L ω).kept I K).size : ℝ) / L - a) - (1 - ε) * ((n L ω : ℝ) / (r * L : ℕ) - ν) := by
      rw [Nat.cast_mul, ← div_div]
      ring
    rw [e]
    have h3 : |(1 - ε) * ((n L ω : ℝ) / (r * L : ℕ) - ν)| < δ/2 := by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 - ε)]
      nlinarith [abs_nonneg ((n L ω : ℝ) / (r * L : ℕ) - ν), h2.2]
    calc _ ≤ |(((S L ω).kept I K).size : ℝ) / L - a| + |(1 - ε) * ((n L ω : ℝ) / (r * L : ℕ) - ν)| := abs_sub _ _
      _ < δ := by linarith [h2.1]
  · -- the deviation
    have h1 : Tendsto (fun L => (∑ i ∈ I, P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))}) +
        P L {ω | ¬ (S L ω).Near hgt G (w L ω) 1}) atTop (𝓝 0) := by
      have h2 : Tendsto (fun L => ∑ i ∈ I, P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))}) atTop
          (𝓝 (∑ i ∈ I, (0:ℝ≥0∞))) := tendsto_finsetSum I hc
      simpa using h2.add (h.cover.dev 1 one_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun L =>
      (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le I _) le_rfl))
    by_contra h2
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_not] at h2
    obtain ⟨h3, h5⟩ := h2
    refine hω ⟨fun s => ?_, fun s k => ?_⟩
    · have h4 := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (Finset.univ.filter fun s =>
        (S L ω).t s ∈ I ∧ (S L ω).c s ∈ K) rfl s)).2
      exact (hKG' h4.2).1
    · have h4 := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (Finset.univ.filter fun s =>
        (S L ω).t s ∈ I ∧ (S L ω).c s ∈ K) rfl s)).2
      obtain ⟨q, h6, h7⟩ := h3 _ h4.1 _ rfl h4.2 k
      obtain ⟨q', h8, h9, -⟩ := h5.2 _ k
      have h10 : q = q' := Option.some_injective _ (h6.symm.trans h8)
      exact ⟨q, h6, h10 ▸ h9, h7⟩

end Main

#print axioms sandwich
#print axioms CoveredBy.numOn
#print axioms CoveredBy.kept
#print axioms ExpAccurate.retained
end XXZ.AnnalsGibbs.TBA.Asg
end
