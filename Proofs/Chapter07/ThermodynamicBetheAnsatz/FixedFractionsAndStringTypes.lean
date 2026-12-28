import AnnalsGibbs.ClaudeTBAExam
import AnnalsGibbs.ClaudeTBAEvenP

/-!
Corollary 1.2 (01_introduction.tex; proof in 14_limits.tex, lines 34-65).

Fix 0 < ε < 1 and let M be the number of the physical roots.  Then there is c > 0 such that with probability tending to one
disjoint strings contain at least (1-ε)M physical roots with a maximum deviation at most e^{-cL}.

The input is the conclusion of Theorem 6.2 (of Theorem 6.1 at rational angles): the strings of Theorem A(ii) have a deviation
at most e^{-cL} for each fixed type on each fixed compact interval of centres that avoids 0 and, on the circle, π.  The exponent
c > 0 depends on the type and on the interval.  The proof takes finitely many types and one compact set which carry more than
(1-ε/3)ν and keeps the strings of these types with centre there.  A lower bound for their number is enough, so no condition on
the boundary of the compact set is needed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction ENNReal

namespace XXZ.AnnalsGibbs.TBA.Asg
open Raw

/-! ### Selecting some of the strings -/

section Sub
variable {X Z ι : Type*} {len : ι → ℕ} {n : ℕ}

/-- The strings s ∈ A of the family S. -/
def Strings.sub (S : Strings len X n) (A : Finset (Fin S.m)) : Strings len X n where
  m := A.card
  t s := S.t (A.orderEmbOfFin rfl s)
  c s := S.c (A.orderEmbOfFin rfl s)
  a s k := S.a (A.orderEmbOfFin rfl s) k
  pos s := S.pos _
  inj := by
    rintro ⟨s, k⟩ ⟨s', k'⟩ h
    have h1 := S.inj (a₁ := ⟨A.orderEmbOfFin rfl s, k⟩) (a₂ := ⟨A.orderEmbOfFin rfl s', k'⟩) h
    have h2 : s = s' := (A.orderEmbOfFin rfl).injective (Sigma.mk.inj h1).1
    subst h2
    have h3 := eq_of_heq (Sigma.mk.inj h1).2
    rw [h3]

/-- The number of the roots that belong to the strings.  The strings are disjoint. -/
def Strings.size (S : Strings len X n) : ℕ := ∑ s, len (S.t s)

theorem Strings.size_eq (S : Strings len X n) : S.size = {i | ∃ s k, S.a s k = i}.ncard := by
  have h1 : {i | ∃ s k, S.a s k = i} = range fun p : Σ s, Fin (len (S.t s)) => S.a p.1 p.2 := by
    ext i
    constructor
    · rintro ⟨s, k, h⟩; exact ⟨⟨s, k⟩, h⟩
    · rintro ⟨⟨s, k⟩, h⟩; exact ⟨s, k, h⟩
  rw [h1, ← image_univ, ncard_image_of_injective _ S.inj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rfl

theorem Strings.sub_size (S : Strings len X n) (A : Finset (Fin S.m)) : (S.sub A).size = ∑ s ∈ A, len (S.t s) := by
  unfold Strings.size
  change ∑ s : Fin A.card, len (S.t (A.orderEmbOfFin rfl s)) = _
  rw [← Finset.sum_image (f := fun s => len (S.t s)) (s := Finset.univ) (g := A.orderEmbOfFin rfl)
    fun a _ b _ h => (A.orderEmbOfFin rfl).injective h]
  congr 1
  ext s
  simp

variable [PseudoMetricSpace X] [PseudoMetricSpace Z]

/-- Every string of type i with centre in K has a deviation at most δ from its ideal positions. -/
def Strings.NearOn (S : Strings len X n) (hgt : ι → ℕ → Z) (w : Fin n → Option (X × Z)) (i : ι) (K : Set X) (δ : ℝ) : Prop :=
  ∀ s, S.t s = i → S.c s ∈ K → ∀ k, ∃ q, w (S.a s k) = some q ∧ dist q (S.c s, hgt (S.t s) (k+1)) ≤ δ

theorem Strings.Near.nearOn {S : Strings len X n} {hgt : ι → ℕ → Z} {G : Set X} {w : Fin n → Option (X × Z)} {δ : ℝ}
    (h : S.Near hgt G w δ) (i : ι) (K : Set X) : S.NearOn hgt w i K δ := fun s _ _ k =>
  let ⟨q, h1, _, h3⟩ := h.2 s k; ⟨q, h1, h3⟩

theorem Strings.NearOn.mono {S : Strings len X n} {hgt : ι → ℕ → Z} {w : Fin n → Option (X × Z)} {i : ι} {K K' : Set X} {δ δ' : ℝ}
    (h : S.NearOn hgt w i K δ) (hK : K' ⊆ K) (hδ : δ ≤ δ') : S.NearOn hgt w i K' δ' := fun s h1 h2 k =>
  let ⟨q, h3, h4⟩ := h s h1 (hK h2) k; ⟨q, h3, h4.trans hδ⟩

end Sub

/-! ### The corollary for a family of strings -/

section Main
variable {X Z ι : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Z]
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ}

/-- The conclusion of Theorem 6.2, and of Theorem 6.1 at rational angles: disjoint strings as in Theorem A(ii), and for each
type i and each compact interval K of centres in G outside E there is c > 0 such that with probability tending to one all strings
of type i with centre in K have a deviation at most e^{-cL}.  Here E contains 0 and, on the circle, π.  A compact interval is a
compact connected set. -/
structure ExpAccurate (P : ∀ L, Measure (Ω L)) (r : ℕ) (lam : Measure X) (len : ι → ℕ) (hgt : ι → ℕ → Z) (ρ : ι → X → ℝ)
    (G E : Set X) (w : ∀ L ω, Fin (n L ω) → Option (X × Z)) (S : ∀ L ω, Strings len X (n L ω)) : Prop where
  cover : CoveredBy P r lam len hgt ρ G w S
  acc : ∀ i, 1 ≤ len i → ∀ K : Set X, IsCompact K → IsPreconnected K → K ⊆ G \ E →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))}) atTop (𝓝 0)

variable [BorelSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X] {P : ∀ L, Measure (Ω L)} {r : ℕ} {lam : Measure X}
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G E : Set X} {w : ∀ L ω, Fin (n L ω) → Option (X × Z)}
  {S : ∀ L ω, Strings len X (n L ω)}

/-- The accuracy on compact intervals gives the accuracy on every compact set, since finitely many intervals cover it. -/
theorem ExpAccurate.compact [LocallyConnectedSpace X] (h : ExpAccurate P r lam len hgt ρ G E w S) (hU : IsOpen (G \ E)) {i : ι}
    (hi : 1 ≤ len i) {K : Set X} (hK : IsCompact K) (hKG : K ⊆ G \ E) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))}) atTop (𝓝 0) := by
  refine IsCompact.induction_on (p := fun K => ∃ c : ℝ, 0 < c ∧
    Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))}) atTop (𝓝 0)) hK ?_ ?_ ?_ fun x hx => ?_
  · refine ⟨1, one_pos, ?_⟩
    have h1 : ∀ L, {ω | ¬ (S L ω).NearOn hgt (w L ω) i ∅ (Real.exp (-1 * L))} = ∅ := fun L => by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      exact fun s _ h => absurd h (notMem_empty _)
    simp only [h1, measure_empty]
    exact tendsto_const_nhds
  · rintro K K' hKK ⟨c, hc, h1⟩
    exact ⟨c, hc, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun L =>
      measure_mono fun ω hω h2 => hω (h2.mono hKK le_rfl)⟩
  · rintro K K' ⟨c, hc, h1⟩ ⟨c', hc', h2⟩
    refine ⟨min c c', lt_min hc hc', ?_⟩
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun L =>
      (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra h4
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h4
    have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
    refine hω fun s h5 h6 => h6.elim (fun h6 => ?_) fun h6 => ?_
    · exact h4.1.mono subset_rfl (Real.exp_le_exp.2 (by nlinarith [min_le_left c c'])) s h5 h6
    · exact h4.2.mono subset_rfl (Real.exp_le_exp.2 (by nlinarith [min_le_right c c'])) s h5 h6
  · obtain ⟨N, hN, hxN, hNU⟩ := exists_compact_subset hU (hKG hx)
    have h1 : connectedComponentIn (interior N) x ∈ 𝓝 x := connectedComponentIn_mem_nhds (isOpen_interior.mem_nhds hxN)
    have h2 : closure (connectedComponentIn (interior N) x) ⊆ N :=
      closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) hN.isClosed
    exact ⟨closure (connectedComponentIn (interior N) x), mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset h1 subset_closure),
      h.acc i hi _ (hN.of_isClosed_subset isClosed_closure h2) isPreconnected_connectedComponentIn.closure (h2.trans hNU)⟩

/-- **Finitely many types on a compact set.**  There are a finite set I of types and compact sets K₀ ⊂ int K, K ⊂ G∖E, with
Σ_{i∈I} len_i r ∫_{K₀} ρ_i > ν - η. -/
theorem exists_types (hD : Dn lam len ρ) (hG : IsOpen G) (hE : IsClosed E) (hE0 : lam E = 0) {ν : ℝ}
    (hm : ∀ i, 1 ≤ len i → r * ∫ x in G, ρ i x ∂lam = ∫ x, ρ i x ∂lam) (hν : ∑' i, (len i : ℝ) * ∫ x, ρ i x ∂lam = ν)
    {η : ℝ} (hη : 0 < η) : ∃ (I : Finset ι) (K₀ K : Set X), (∀ i ∈ I, 1 ≤ len i) ∧ IsCompact K₀ ∧ IsCompact K ∧ K₀ ⊆ interior K ∧
      K ⊆ G \ E ∧ ν - η < ∑ i ∈ I, (len i : ℝ) * (r * ∫ x in K₀, ρ i x ∂lam) := by
  classical
  have h1 : ∀ᶠ I : Finset ι in atTop, ν - η < ∑ i ∈ I, (len i : ℝ) * ∫ x, ρ i x ∂lam := by
    have h2 := hD.summ.hasSum
    rw [hν] at h2
    exact h2.eventually_const_lt (by linarith)
  obtain ⟨I₀, h3⟩ := h1.exists
  set I := I₀.filter fun i => 1 ≤ len i with hI
  have h4 : ν - η < ∑ i ∈ I, (len i : ℝ) * ∫ x, ρ i x ∂lam := by
    rw [hI, Finset.sum_filter_of_ne]
    · exact h3
    · intro i _ h
      by_contra h5
      exact h (by rw [show len i = 0 by omega]; simp)
  have hI1 : ∀ i ∈ I, 1 ≤ len i := fun i hi => (Finset.mem_filter.1 hi).2
  have hU : IsOpen (G \ E) := hG.sdiff hE
  obtain ⟨F, hF1, hF2, -, hF3, hF4⟩ : ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ G \ E) ∧ True ∧
      ⋃ n, F n = G \ E ∧ Monotone F := by
    obtain ⟨F, h5, h6, h7, h8⟩ := hU.exists_iUnion_isClosed
    exact ⟨F, h5, h6, trivial, h7, h8⟩
  set C : ℕ → Set X := fun n => F n ∩ compactCovering X n with hC
  have hC1 : ∀ n, IsCompact (C n) := fun n => (isCompact_compactCovering X n).inter_left (hF1 n)
  have hC2 : Monotone C := fun a b h => inter_subset_inter (hF4 h) (compactCovering_subset X h)
  have hC3 : ⋃ n, C n = G \ E := by
    refine subset_antisymm (iUnion_subset fun n => inter_subset_left.trans (hF2 n)) fun x hx => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hF3 ▸ hx)
    obtain ⟨b, hb⟩ := exists_mem_compactCovering x
    exact mem_iUnion.2 ⟨max a b, hF4 (le_max_left a b) ha, compactCovering_subset X (le_max_right a b) hb⟩
  have h5 : ∀ i ∈ I, Tendsto (fun n => (len i : ℝ) * (r * ∫ x in C n, ρ i x ∂lam)) atTop
      (𝓝 ((len i : ℝ) * ∫ x, ρ i x ∂lam)) := fun i hi => by
    have h6 := tendsto_setIntegral_of_monotone (f := ρ i) (μ := lam) (fun n => (hC1 n).measurableSet) hC2
      (hD.int i (hI1 i hi)).integrableOn
    rw [hC3, setIntegral_congr_set (sdiff_null_ae_eq_self hE0)] at h6
    have h7 := (h6.const_mul (r:ℝ)).const_mul (len i : ℝ)
    rwa [hm i (hI1 i hi)] at h7
  obtain ⟨N, hN⟩ := ((tendsto_finsetSum I h5).eventually_const_lt h4).exists
  obtain ⟨K, hK1, hK2, hK3⟩ := exists_compact_between (hC1 N) hU (hC3 ▸ subset_iUnion C N)
  exact ⟨I, C N, K, hI1, hC1 N, hK1, hK2, hK3, hN⟩

/-- **Corollary 1.2 for a family of strings.**  M = n/r is the number of the physical roots, ν its limit per site.  For every
0 < ε < 1 there is c > 0 such that with probability tending to one there are disjoint strings that contain at least (1-ε)M
physical roots and have a maximum deviation at most e^{-cL}. -/
theorem ExpAccurate.fixed_fraction [LocallyConnectedSpace X] (h : ExpAccurate P r lam len hgt ρ G E w S) (hr : 0 < r)
    (hD : Dn lam len ρ) (hG : IsOpen G) (hE : IsClosed E) (hE0 : lam E = 0) {ν : ℝ} (hν0 : 0 < ν)
    (hm : ∀ i, 1 ≤ len i → r * ∫ x in G, ρ i x ∂lam = ∫ x, ρ i x ∂lam)
    (hν : ∑' i, (len i : ℝ) * ∫ x, ρ i x ∂lam = ν)
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (r * L : ℕ) - ν|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ ∃ S' : Strings len X (n L ω),
      S'.Near hgt G (w L ω) (Real.exp (-c * L)) ∧ (1 - ε) * ((n L ω : ℝ) / r) ≤ S'.size}) atTop (𝓝 0) := by
  classical
  obtain ⟨I, K₀, K, hI, hK0, hK, hKK, hKG, hlow⟩ := exists_types (r := r) hD hG hE hE0 hm hν (η := ε * ν / 3) (by positivity)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  -- the common exponent
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ i ∈ I, Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))}) atTop
      (𝓝 0) := by
    clear hlow
    induction I using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert i I hi ih =>
      obtain ⟨c, hc, h1⟩ := ih fun k hk => hI k (Finset.mem_insert_of_mem hk)
      obtain ⟨c', hc', h2⟩ := h.compact (hG.sdiff hE) (hI i (Finset.mem_insert_self i I)) hK hKG
      have key : ∀ (k : ι) (a : ℝ), min c c' ≤ a →
          Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) k K (Real.exp (-a * L))}) atTop (𝓝 0) →
          Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) k K (Real.exp (-(min c c') * L))}) atTop (𝓝 0) := by
        intro k a ha h3
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun L => ?_
        refine measure_mono fun ω hω h4 => hω (h4.mono subset_rfl (Real.exp_le_exp.2 ?_))
        have : (0:ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith
      refine ⟨min c c', lt_min hc hc', fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact key _ c' (min_le_right _ _) h2
      · exact key k c (min_le_left _ _) (h1 k hk)
  obtain ⟨c, hc0, hc⟩ := hc
  -- a test function between the two compact sets
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_bounded_zero_one_of_closed (isClosed_compl_iff.2 isOpen_interior) hK0.isClosed
    (s := (interior K)ᶜ) (disjoint_compl_left_iff_subset.2 hKK)
  set A : ℝ := ∑ i ∈ I, (len i : ℝ) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  set δ : ℝ := ε * ν / (3 * (A + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδA : A * δ ≤ ε * ν / 3 := by
    rw [hδ, show A * (ε * ν / (3 * (A + 1))) = ε * ν / 3 * (A / (A + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  refine ⟨c, hc0, ?_⟩
  have hbad : Tendsto (fun L => (∑ i ∈ I, (P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))} +
      P L {ω | δ ≤ |(S L ω).sum i f / L - r * ∫ x in G, f x * ρ i x ∂lam|})) +
      (P L {ω | ¬ (S L ω).Near hgt G (w L ω) 1} + P L {ω | ε * ν / 3 ≤ |(n L ω : ℝ) / (r * L : ℕ) - ν|})) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L => ∑ i ∈ I, (P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))} +
        P L {ω | δ ≤ |(S L ω).sum i f / L - r * ∫ x in G, f x * ρ i x ∂lam|})) atTop (𝓝 (∑ i ∈ I, (0 + 0))) :=
      tendsto_finsetSum I fun i hi => (hc i hi).add (h.cover.cen i (hI i hi) f δ hδ0)
    simpa using h1.add ((h.cover.dev 1 one_pos).add (hM (ε * ν / 3) (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add
    ((measure_biUnion_finset_le I fun i => {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))} ∪
      {ω | δ ≤ |(S L ω).sum i f / L - r * ∫ x in G, f x * ρ i x ∂lam|}).trans
        (Finset.sum_le_sum fun i _ => measure_union_le _ _)) (measure_union_le _ _)))
  by_contra hω'
  simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_not, not_le] at hω'
  obtain ⟨h1, h2, h3⟩ := hω'
  refine hω ⟨(S L ω).sub (Finset.univ.filter fun s => (S L ω).t s ∈ I ∧ (S L ω).c s ∈ K), ⟨fun s => ?_, fun s k => ?_⟩, ?_⟩
  · have h4 := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (Finset.univ.filter fun s =>
      (S L ω).t s ∈ I ∧ (S L ω).c s ∈ K) rfl s)).2
    exact (hKG h4.2).1
  · have h4 := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (Finset.univ.filter fun s =>
      (S L ω).t s ∈ I ∧ (S L ω).c s ∈ K) rfl s)).2
    obtain ⟨q, h5, h6⟩ := (h1 _ h4.1).1 _ rfl h4.2 k
    obtain ⟨q', h7, h8, -⟩ := h2.2 _ k
    have h9 : q = q' := Option.some_injective _ (h5.symm.trans h7)
    exact ⟨q, h5, h9 ▸ h8, h6⟩
  · -- the number of the roots
    rw [Strings.sub_size]
    have h4 : ∀ i ∈ I, r * ∫ x in K₀, ρ i x ∂lam - δ ≤ ((S L ω).sum i f) / L := fun i hi => by
      have h5 := (abs_lt.1 (h1 i hi).2).1
      have h6 : ∫ x in K₀, ρ i x ∂lam ≤ ∫ x in G, f x * ρ i x ∂lam := by
        have h7 := hD.int i (hI i hi)
        have h8 : Integrable (fun x => f x * ρ i x) lam := h7.bdd_mul f.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => (f.norm_coe_le_norm x))
        calc ∫ x in K₀, ρ i x ∂lam = ∫ x in K₀, f x * ρ i x ∂lam :=
              setIntegral_congr_fun hK0.measurableSet fun x hx => by
                change ρ i x = f x * ρ i x
                rw [hf1 hx]; simp
          _ ≤ ∫ x in G, f x * ρ i x ∂lam := by
              refine setIntegral_mono_set h8.integrableOn ?_
                (Eventually.of_forall fun x hx => (hKG (interior_subset (hKK hx))).1)
              filter_upwards [ae_restrict_of_ae (hD.nonneg i (hI i hi))] with x hx
              exact mul_nonneg (hf01 x).1 hx
      have h9 := mul_le_mul_of_nonneg_left h6 hr'.le
      linarith
    have h10 : ∑ i ∈ I, (len i : ℝ) * (S L ω).sum i f ≤
        ((∑ s ∈ Finset.univ.filter (fun s => (S L ω).t s ∈ I ∧ (S L ω).c s ∈ K), len ((S L ω).t s) : ℕ) : ℝ) := by
      have e1 : ∑ i ∈ I, (len i : ℝ) * (S L ω).sum i f =
          ∑ s, if (S L ω).t s ∈ I then (len ((S L ω).t s) : ℝ) * f ((S L ω).c s) else 0 := by
        have e2 : ∀ i, (len i : ℝ) * (S L ω).sum i f = ∑ s, if (S L ω).t s = i then (len i : ℝ) * f ((S L ω).c s) else 0 :=
          fun i => by
            unfold Strings.sum
            rw [Finset.mul_sum, Finset.sum_filter]
        simp only [e2]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_ite_eq I _ _
      rw [e1, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases h12 : (S L ω).t s ∈ I
      · rw [ite_eq_left h12]
        by_cases h13 : (S L ω).c s ∈ K
        · rw [ite_eq_left ⟨h12, h13⟩]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hf01 _).2
        · rw [ite_eq_right fun h => h13 h.2, hf0 fun h => h13 (interior_subset h)]
          simp
      · rw [ite_eq_right h12, ite_eq_right fun h => h12 h.1]
    refine le_trans ?_ h10
    have h11 := (abs_lt.1 h3).2
    have h14 : ν - ε * ν / 3 - A * δ ≤ (∑ i ∈ I, (len i : ℝ) * (S L ω).sum i f) / L := by
      calc ν - ε * ν / 3 - A * δ ≤ ∑ i ∈ I, (len i : ℝ) * (r * ∫ x in K₀, ρ i x ∂lam) - A * δ := by linarith
        _ = ∑ i ∈ I, (len i : ℝ) * (r * ∫ x in K₀, ρ i x ∂lam - δ) := by
            rw [hA, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ I, (len i : ℝ) * ((S L ω).sum i f / L) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h4 i hi) (Nat.cast_nonneg _)
        _ = (∑ i ∈ I, (len i : ℝ) * (S L ω).sum i f) / L := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by ring
    rw [le_div_iff₀ hL'] at h14
    have h15 : (n L ω : ℝ) / r < (ν + ε * ν / 3) * L := by
      have h16 : (n L ω : ℝ) / (r * L : ℕ) < ν + ε * ν / 3 := by linarith
      rw [Nat.cast_mul, ← div_div, div_lt_iff₀ hL'] at h16
      exact h16
    have h17 := mul_le_mul_of_nonneg_left h15.le (by linarith : 0 ≤ 1 - ε)
    have h18 : (1 - ε) * ((ν + ε * ν / 3) * L) ≤ (ν - ε * ν / 3 - A * δ) * L := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hL'.le
      nlinarith [mul_pos (mul_pos hε hε) hν0]
    linarith

end Main

/-! ### The corollary for the chain -/

section Regimes
open Lim Axis
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ}

theorem locallyConnected_circ : LocallyConnectedSpace Circ :=
  (QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (2 * π))).isCoinducing.locallyConnectedSpace

/-- The mass of an even density on ℝ: all x for periodic ends, twice the half-line for open ends. -/
theorem halfR_even (e : Ends) {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) : (e.r : ℝ) * ∫ x in halfR e, f x = ∫ x, f x := by
  cases e with
  | per tw h0 => simp only [Ends.r, halfR, Nat.cast_one, one_mul, setIntegral_univ]
  | op gm gp =>
    have h3 := integral_comp_abs (f := f)
    simp only [Ends.r, halfR, Nat.cast_ofNat]
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rcases abs_choice x with h | h <;> simp only [h, hf]

/-- The same on the circle, with 0 < x < π for open ends. -/
theorem halfC_even (e : Ends) {f : Circ → ℝ} (hc : Continuous f) (hf : ∀ x, f (-x) = f x) :
    (e.r : ℝ) * ∫ x in halfC e, f x = ∫ x, f x := by
  cases e with
  | per tw h0 => simp only [Ends.r, halfC, Nat.cast_one, one_mul, setIntegral_univ]
  | op gm gp =>
    rw [← circ_half hc hf, halfC_integral gm gp f]
    simp only [Ends.r, Nat.cast_ofNat]

/-- Σ_j j∫ρ_j over j ≥ 0 is the density (4.7). -/
theorem mass_axis {X : Type*} [MeasurableSpace X] (μ : Measure X) {H T : ℕ → X → ℝ}
    (h : Summable fun j : ℕ => (j:ℝ) * ∫ x, (T j x - H j x) ∂μ) :
    ∑' j : ℕ, ((fun j : ℕ => j) j : ℝ) * ∫ x, (T j x - H j x) ∂μ = densityTBA μ H T := by
  rw [densityTBA, h.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]

/-- The conclusion of Corollary 1.2: for every 0 < ε < 1 there is c > 0 such that with probability tending to one disjoint
strings over G contain at least (1-ε)M of the M = n/r physical roots and have a maximum deviation at most e^{-cL}. -/
def FixedFraction {X Z ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] (P : ∀ L, Measure (Ω L)) (r : ℕ) (len : ι → ℕ)
    (hgt : ι → ℕ → Z) (G : Set X) (w : ∀ L ω, Fin (n L ω) → Option (X × Z)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ ∃ S' : Strings len X (n L ω),
    S'.Near hgt G (w L ω) (Real.exp (-c * L)) ∧ (1 - ε) * ((n L ω : ℝ) / r) ≤ S'.size}) atTop (𝓝 0)

section Axial

/-- **Corollary 1.2 at Δ = 1.**  Let 0 < ν ≤ 1/2, let z ≤ 0 be the field with P_z = ν - 1/2, and let the number of the lifted
roots divided by rL converge to ν in probability.  The input h is the conclusion of Theorem 6.2. -/
theorem fixed_fraction_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0) (hν0 : 0 < ν)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z) (e : Ends) (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {S : ∀ L ω, Strings (fun j : ℕ => j) ℝ (n L ω)}
    (h : ExpAccurate P e.r volume (fun j : ℕ => j) (axisH 1) (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfR e) {0}
      (fun L ω i => posR (r L ω i)) S) :
    FixedFraction P e.r (fun j : ℕ => j) (axisH 1) (halfR e) fun L ω i => posR (r L ω i) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' := hl z b; have hT' := hT z b
  rw [← hs] at hl' hT'
  have D : Dn volume (fun j : ℕ => j) (fun j x => T z b j x - holes (l z b) (T z b) j x) :=
    Dn.of_competitor (M := lineModel) (equilibrium_competitor lineModel hl' hT')
  have hd' := ((field_isotropic hl hT).deriv_z z hz b).unique hd
  intro ε hε hε1
  refine h.fixed_fraction (e.r_pos) D (halfR_open e) isClosed_singleton (measure_singleton _) hν0 (fun j hj => halfR_even e
    fun x => ?_) ((mass_axis volume D.summ).trans (by linarith)) hν hε hε1
  simp only [holes]
  rw [(lineModel.solution_eq hl' hT' hj (-x)).1, (lineModel.solution_eq hl' hT' hj (-x)).2, lineModel.l_even, lineModel.T_even,
    (lineModel.solution_eq hl' hT' hj x).1, (lineModel.solution_eq hl' hT' hj x).2]

/-- **Corollary 1.2 for Δ > 1**, with intervals of centres that avoid 0 and π. -/
theorem fixed_fraction_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0) (hν0 : 0 < ν)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z) (e : Ends) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {S : ∀ L ω, Strings (fun j : ℕ => j) Circ (n L ω)}
    (h : ExpAccurate P e.r volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (halfC e) {((0:ℝ) : Circ), ((π:ℝ) : Circ)} (fun L ω i => posC (r L ω i)) S) :
    FixedFraction P e.r (fun j : ℕ => j) (axisH (Real.arcosh Δ)) (halfC e) fun L ω i => posC (r L ω i) := by
  set M := circleModel Δ hΔ
  have hl' : NonlinearTBA volume M.S.s M.g b z (l z b) := hl z b
  have hT' : LinearTBA volume M.S.s (fun j x => fill (l z b j x)) (T z b) := hT z b
  have D : Dn volume (fun j : ℕ => j) (fun j x => T z b j x - holes (l z b) (T z b) j x) :=
    Dn.of_competitor (M := M) (equilibrium_competitor M hl' hT')
  have hd' := ((field_easyAxis hΔ hl hT).deriv_z z hz b).unique hd
  have e1 : ∀ j : ℕ, 1 ≤ j → (fun x => T z b j x - holes (l z b) (T z b) j x) =
      fun x => M.T z b j x - fill (M.l z b j x) * M.T z b j x := fun j hj => funext fun x => by
    simp only [holes]
    rw [(M.solution_eq hl' hT' hj x).1, (M.solution_eq hl' hT' hj x).2]
  intro ε hε hε1
  haveI := locallyConnected_circ
  refine h.fixed_fraction (e.r_pos) D (halfC_open e) (toFinite _).isClosed ((toFinite _).measure_zero _) hν0
    (fun j hj => ?_) ((mass_axis volume D.summ).trans (by linarith)) hν hε hε1
  rw [e1 j hj]
  have hc : Continuous fun x => M.T z b j x - fill (M.l z b j x) * M.T z b j x := (M.T_cont z b j).sub (M.H_cont z b j)
  exact halfC_even e hc fun x => by rw [M.l_even, M.T_even]

end Axial

section Planar
open Plane

/-- Σ_i u_i∫ρ_i over all species of the table is ν. -/
theorem mass_plane {α : ℝ} {N : ℕ∞} (hL : IsLen α N) (b z : ℝ) :
    ∑' i : Sp N, (i.1.len α : ℝ) * ∫ x, spd (rhoE N α b z) (tauE N α b z) i.1 x = nuE N α b z :=
  ((hasSum_sp (f := fun i => (i.len α : ℝ) * ∫ x, spd (rhoE N α b z) (tauE N α b z) i x)).2
    ((eqComp hL b z).summable_nu hL).hasSum).tsum_eq

/-- **Corollary 1.2 for 0 < α ≤ 1/2**, at rational angles (N finite) and at irrational angles (N = ∞).  The input h is the
conclusion of Theorem 6.1 at rational and of Theorem 6.2 at irrational angles. -/
theorem fixed_fraction_easyPlane {α : ℝ} {N : ℕ∞} (hL : IsLen α N) {b z ν : ℝ} (hz : N = ⊤ → z ≤ 0) (hν0 : 0 < ν)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (e : Ends) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {S : ∀ L ω, Strings (fun i : Sp N => i.1.len α) ℝ (n L ω)}
    (h : ExpAccurate P e.r volume (fun i : Sp N => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE N α b z) (tauE N α b z) i.1) (halfR e) {0} (fun L ω i => posP (r L ω i)) S) :
    FixedFraction P e.r (fun i : Sp N => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ)) (halfR e)
      fun L ω i => posP (r L ω i) := by
  have hd' := ((variational hL b (z := z) hz).deriv_z).unique hd
  intro ε hε hε1
  exact h.fixed_fraction (e.r_pos) (Dn_of_competitor hL (eqComp hL b z)) (halfR_open e) isClosed_singleton (measure_singleton _)
    hν0 (fun i _ => halfR_even e (spd_even hL b z i)) ((mass_plane hL b z).trans (by linarith)) hν hε hε1

/-- **Corollary 1.2 for 1/2 < α < 1.**  The densities are those at 1-α with b replaced by -b, the lengths and the angles are
those of Definition 1.1 at α, and the roots are the points w + iπ. -/
theorem fixed_fraction_large {α : ℝ} (hα : 1/2 < α) {N : ℕ∞} (hL : IsLen (1-α) N) {b z ν : ℝ} (hz : N = ⊤ → z ≤ 0) (hν0 : 0 < ν)
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (e : Ends) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {S : ∀ L ω, Strings (fun i : Sp N => Ang.lenR α i.1) ℝ (n L ω)}
    (h : ExpAccurate P e.r volume (fun i : Sp N => Ang.lenR α i.1) (fun i k => ((Ang.angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE N (1-α) (-b) z) (tauE N (1-α) (-b) z) i.1) (halfR e) {0} (fun L ω i => posP (Ang.shiftP (r L ω i))) S) :
    FixedFraction P e.r (fun i : Sp N => Ang.lenR α i.1) (fun i k => ((Ang.angleR α i.1 k : ℝ) : Circ)) (halfR e)
      fun L ω i => posP (Ang.shiftP (r L ω i)) := by
  have e1 : (fun i : Sp N => Ang.lenR α i.1) = fun i => i.1.len (1-α) := funext fun i => ite_eq_right (not_le.2 hα)
  have hd' := ((variational hL (-b) (z := z) hz).deriv_z).unique hd
  have D : Dn volume (fun i : Sp N => Ang.lenR α i.1) fun i => spd (rhoE N (1-α) (-b) z) (tauE N (1-α) (-b) z) i.1 := by
    rw [e1]; exact Dn_of_competitor hL (eqComp hL (-b) z)
  have hm : ∑' i : Sp N, (Ang.lenR α i.1 : ℝ) * ∫ x, spd (rhoE N (1-α) (-b) z) (tauE N (1-α) (-b) z) i.1 x = ν := by
    have h2 := mass_plane hL (-b) z
    have h3 : ∀ i : Sp N, Ang.lenR α i.1 = i.1.len (1-α) := fun i => congrFun e1 i
    simp only [h3]
    rw [h2]; linarith
  intro ε hε hε1
  exact h.fixed_fraction (e.r_pos) D (halfR_open e) isClosed_singleton (measure_singleton _) hν0
    (fun i _ => halfR_even e (spd_even hL (-b) z i)) hm hν hε hε1

end Planar
end Regimes

end XXZ.AnnalsGibbs.TBA.Asg
end
