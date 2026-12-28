import Bridge.SixFixedA

/-!
Theorems 6.1 and 6.2 with exponents that do not depend on the sequence h_L (13b_precision.tex:5-15; 13c_distinct.tex:2-7,
246-271).

The exponents c_{i,K} of Theorem 6.2 and c_K of Theorem 6.1 are chosen first; then for every h_L → ∞ with h_L = o(L) there is one
family of strings with the deviation e^{-h_L}, and with e^{-c_{i,K}L} or e^{-c_K L} over every compact set K at the same time.
The theorems `*_family` are for a set A of laws, for example the Gibbs laws conditioned on N = M_L for all sequences M_L/L → ν and
the law of the full ensemble: the exponents are the same for all laws in A.

* `fixed_of_rates`: let c_{i,l} > 0 be given for the types i and the members K_l of a sequence of sets.  Suppose that for every
  κ > 0 there is ε > 0 such that, with probability tending to one, whichever strings of the first scale with the error ε are
  taken, at most κrL strings of type i with centre in K_l have a deviation larger than e^{-c_{i,l}L}.  Then one family of strings
  satisfies Theorem 6.1 and has the deviations e^{-c_{i,l}L} for all i and l;
* `compact_rates`: the exponents c_{i,K} for the compact sets K, from those of the sets K_l;
* `fixed_family`, `fixed_uniform`: Theorem 6.2.  The first scale is run with h_L + √L instead of h_L.  This is possible because
  strings with the deviation e^{-h_L-√L} have the deviation e^{-h_L}; the loss of few strings is then needed for the one sequence
  √L only, and its exponents do not depend on h;
* `fixed_line_family`, `fixed_circle_family` and, for one law, `fixed_line_uniform`, `fixed_circle_uniform`: Theorem 6.2 for
  centres on ℝ and on ℝ/2πℤ, from the strings over intervals;
* `exp_of_rates`, `exp_line_family`, `exp_line_uniform`: Theorem 6.1, both parts (rational easy-plane angles), with exponents c_K
  that depend neither on h nor on the type.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Lim

section General
variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G E : Set X}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
  {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {r : ℕ} {Pos : ∀ L, Ω L → ι → X → Prop} {h : ℕ → ℝ}

/-- One step of the removal: the strings of type i with centre in K and a deviation larger than δ are removed.  The other
properties of the strings remain true. -/
theorem remove_far {n N : ℕ} {w : Fin n → Option (X × Z)} {S : Strings len X n} {ε κ δ : ℝ}
    (hS : Fits lam len hgt ρ G N w ε S) (i : ι) (K : Set X) (hκ : 0 ≤ κ)
    (hf : ((far S hgt w i K δ).ncard : ℝ) ≤ κ * N) :
    ∃ A : Finset (Fin S.m), Fits lam len hgt ρ G N w (ε + len i * κ) (S.sub A) ∧ (S.sub A).NearOn hgt w i K δ := by
  classical
  refine ⟨(toFinite (far S hgt w i K δ)).toFinsetᶜ, fits_sub hS (by positivity) ?_, ?_⟩
  · have a1 : ∑ s ∈ (toFinite (far S hgt w i K δ)).toFinset, (len (S.t s) : ℝ) = ((far S hgt w i K δ).ncard : ℝ) * len i := by
      rw [ncard_eq_toFinset_card _ (toFinite _), ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun s hs => by rw [((Set.Finite.mem_toFinset _).1 hs).1]
    rw [compl_compl, a1]
    nlinarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) (len i))]
  · exact sub_all (S := S) (Φ := fun j x a => j = i → x ∈ K → ∀ m, ∃ q, w (a m) = some q ∧ dist q (x, hgt j (m+1)) ≤ δ)
      fun s hs h1 h2 => by
        by_contra h3
        exact Finset.mem_compl.1 hs ((Set.Finite.mem_toFinset _).2 ⟨h1, h2, h3⟩)

/-- **Theorem 6.2 with given exponents, from the loss of few strings** (13c_distinct.tex:246-271). -/
theorem fixed_of_rates (hr : 0 < r) (hD : Dn lam len ρ)
    (hS : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ ∃ S, Fits lam len hgt ρ G (r * L) (w L ω) ε S ∧
      S.Near hgt G (w L ω) (Real.exp (-h L)) ∧ (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0))
    {K : ℕ → Set X} {c : ι → ℕ → ℝ}
    (hL : ∀ i, 1 ≤ len i → ∀ l, ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => P L {ω | ¬ ∀ S,
      Fits lam len hgt ρ G (r * L) (w L ω) ε S → S.Near hgt G (w L ω) (Real.exp (-h L)) →
      (∀ s, Pos L ω (S.t s) (S.c s)) → Sep S →
      ((far S hgt (w L ω) i (K l) (Real.exp (-c i l * L))).ncard : ℝ) ≤ κ * (r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings len X (n L ω), Strong P r lam len hgt ρ G w Pos h S ∧
      ∀ i l, Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i (K l) (Real.exp (-c i l * L))}) atTop (𝓝 0) := by
  classical
  have := Encodable.ofCountable ι
  -- finitely many types and sets, one after the other
  have key : ∀ (T : Finset (ι × ℕ)) (ε : ℝ), 0 < ε → Tendsto (fun L => P L {ω | ¬ ∃ S,
      Fits lam len hgt ρ G (r * L) (w L ω) ε S ∧ (S.Near hgt G (w L ω) (Real.exp (-h L)) ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S) ∧
      ∀ p ∈ T, S.NearOn hgt (w L ω) p.1 (K p.2) (Real.exp (-c p.1 p.2 * L))}) atTop (𝓝 0) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun ε hε => by simpa using hS ε hε
    | insert p T hp ih =>
      intro ε hε
      by_cases hi : 1 ≤ len p.1
      · have hlen : (0:ℝ) < len p.1 := by exact_mod_cast hi
        obtain ⟨ε', h1, h2⟩ := hL p.1 hi p.2 (ε / (2 * len p.1)) (by positivity)
        have h3 := (ih (min (ε/2) ε') (lt_min (by positivity) h1)).add h2
        rw [add_zero] at h3
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun L => zero_le) fun L =>
          (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_contra hn
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
        obtain ⟨⟨S, h5, ⟨h6, h7, h8⟩, h9⟩, h10⟩ := hn
        obtain ⟨A, h11, h12⟩ := remove_far h5 p.1 (K p.2) (by positivity)
          (h10 S (fits_mono h5 (min_le_right _ _)) h6 h7 h8)
        have e1 : (len p.1 : ℝ) * (ε / (2 * len p.1)) = ε/2 := by field_simp
        refine hω ⟨S.sub A, fits_mono h11 (by linarith [min_le_left (ε/2) ε']),
          ⟨sub_near h6 _, sub_all (Φ := fun i x _ => Pos L ω i x) fun s _ => h7 s, sub_sep h8 _⟩, fun q hq => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact h12
        · exact sub_all (S := S) (A := A) (Φ := fun j x a => j = q.1 → x ∈ K q.2 → ∀ m, ∃ y, w L ω (a m) = some y ∧
            dist y (x, hgt j (m+1)) ≤ Real.exp (-c q.1 q.2 * L)) fun s _ => h9 q hq s
      · refine tendsto_sub (ih ε hε) (Eventually.of_forall fun L ω hω ⟨S, h5, h6, h7⟩ => hω ⟨S, h5, h6, fun q hq => ?_⟩)
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact fun s hs => absurd (hs ▸ S.pos s) hi
        · exact h7 q hq
  -- the diagonal choice
  let T : ℕ → Finset (ι × ℕ) := fun k => ((finite_Iic k).preimage Encodable.encode_injective.injOn).toFinset ×ˢ Finset.range (k+1)
  have hT : ∀ k p, p ∈ T k ↔ Encodable.encode p.1 ≤ k ∧ p.2 ≤ k := fun k p => by
    simp only [T, Finset.mem_product, Set.Finite.mem_toFinset, mem_preimage, mem_Iic, Finset.mem_range, Nat.lt_succ_iff]
  obtain ⟨S, h1, h2⟩ := exists_strings_with (Q := fun k L ω S => (S.Near hgt G (w L ω) (Real.exp (-h L)) ∧
    (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S) ∧ ∀ p ∈ T k, S.NearOn hgt (w L ω) p.1 (K p.2) (Real.exp (-c p.1 p.2 * L))) hr hD
    (fun k k' L ω S hk h => ⟨h.1, fun p hp => h.2 p ((hT _ _).2 (((hT _ _).1 hp).imp (·.trans hk) (·.trans hk)))⟩)
    fun k => key (T k)
  exact ⟨S, ⟨h1, tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h3 => hω h3.1.1),
    tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h3 => hω h3.1.2.1),
    tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h3 => hω h3.1.2.2)⟩, fun i l =>
    tendsto_sub (h2 (max (Encodable.encode i) l)) (Eventually.of_forall fun L ω hω h3 =>
      hω (h3.2 (i, l) ((hT _ _).2 ⟨le_max_left _ _, le_max_right _ _⟩)))⟩

/-- **The exponents for the compact sets.**  If every compact subset of G∖E lies in the union of finitely many of the sets K_l,
there are c_{i,C} > 0 such that the deviations e^{-c_{i,l}L} of the strings of type i over K_l for all l imply the deviations
e^{-c_{i,C}L} over C, for all laws and all families of strings. -/
theorem compact_rates {K : ℕ → Set X} (hK : ∀ C : Set X, IsCompact C → C ⊆ G \ E → ∃ m, C ⊆ ⋃ l ≤ m, K l) {c : ι → ℕ → ℝ}
    (hc : ∀ i l, 0 < c i l) : ∃ d : ι → Set X → ℝ, (∀ i C, 0 < d i C) ∧
      ∀ (P : ∀ L, Measure (Ω L)) (S : ∀ L ω, Strings len X (n L ω)),
      (∀ i l, Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i (K l) (Real.exp (-c i l * L))}) atTop (𝓝 0)) →
      ∀ i C, IsCompact C → C ⊆ G \ E →
        Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i C (Real.exp (-d i C * L))}) atTop (𝓝 0) := by
  classical
  have h1 : ∀ i C, ∃ d : ℝ, 0 < d ∧ (IsCompact C → C ⊆ G \ E → ∃ m, C ⊆ (⋃ l ≤ m, K l) ∧ ∀ l ≤ m, d ≤ c i l) := fun i C => by
    by_cases h : IsCompact C ∧ C ⊆ G \ E
    · obtain ⟨m, hm⟩ := hK C h.1 h.2
      obtain ⟨l₀, -, hl₀⟩ := (Finset.range (m+1)).exists_min_image (c i) ⟨0, by simp⟩
      exact ⟨c i l₀, hc i l₀, fun _ _ => ⟨m, hm, fun l hl => hl₀ l (Finset.mem_range.2 (Nat.lt_succ_of_le hl))⟩⟩
    · exact ⟨1, one_pos, fun h2 h3 => absurd ⟨h2, h3⟩ h⟩
  choose d hd hdc using h1
  refine ⟨d, hd, fun P S hS i C hC hCG => ?_⟩
  obtain ⟨m, h2, h3⟩ := hdc i C hC hCG
  have h4 : Tendsto (fun L => ∑ l ∈ Finset.range (m+1),
      P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i (K l) (Real.exp (-c i l * L))}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun l L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i (K l) (Real.exp (-c i l * L))})
      (Finset.range (m+1)) fun l _ => hS i l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun L => zero_le) fun L =>
    (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le _ _)
  by_contra hn
  simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop, not_exists, not_and, mem_ofPred_eq, not_not] at hn
  refine hω fun s hs hsC k => ?_
  obtain ⟨l, h5, h6⟩ := mem_iUnion₂.1 (h2 hsC)
  obtain ⟨q, h7, h8⟩ := hn l h5 s hs h6 k
  exact ⟨q, h7, h8.trans (Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) L, h3 l h5]))⟩

/-- The sequence √L tends to infinity and is o(L). -/
theorem sqrt_scale : Tendsto (fun L : ℕ => √(L:ℝ)) atTop atTop ∧ Tendsto (fun L : ℕ => √(L:ℝ) / L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℕ => √(L:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨h1, h1.inv_tendsto_atTop.congr fun L => ?_⟩
  simp [Real.sqrt_div_self]

/-- **Theorem 6.2 with exponents that depend neither on h nor on the law.**  A is a set of laws of the same samples.  `hS`:
Theorem 6.1 up to ε, for every law in A and every sequence h_L → ∞, h_L = o(L).  `hF`: the loss of few strings of the type i over
K_l on the second scale for h_L = √L, with one exponent for all laws in A. -/
theorem fixed_family (hr : 0 < r) (hD : Dn lam len ρ) {K : ℕ → Set X}
    (hK : ∀ C : Set X, IsCompact C → C ⊆ G \ E → ∃ m, C ⊆ ⋃ l ≤ m, K l) {A : Set (∀ L, Measure (Ω L))}
    (hS : ∀ P ∈ A, ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => P L {ω | ¬ ∃ S, Fits lam len hgt ρ G (r * L) (w L ω) ε S ∧
        S.Near hgt G (w L ω) (Real.exp (-h L)) ∧ (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0))
    (hF : ∀ i, 1 ≤ len i → ∀ l, ∃ c : ℝ, 0 < c ∧ ∀ P ∈ A, ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => P L {ω | ¬ ∀ S,
        Fits lam len hgt ρ G (r * L) (w L ω) ε S → S.Near hgt G (w L ω) (Real.exp (-(10 * bL (√(L:ℝ)) L))) →
        (∀ s, Pos L ω (S.t s) (S.c s)) → Sep S →
        ((far S hgt (w L ω) i (K l) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ι → Set X → ℝ, (∀ i C, 0 < c i C) ∧ ∀ P ∈ A, ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
      Tendsto (fun L => h L / L) atTop (𝓝 0) → ∃ S : ∀ L ω, Strings len X (n L ω), Strong P r lam len hgt ρ G w Pos h S ∧
        ∀ i, ∀ C : Set X, IsCompact C → C ⊆ G \ E →
          Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i C (Real.exp (-c i C * L))}) atTop (𝓝 0) := by
  classical
  obtain ⟨s1, s2⟩ := sqrt_scale
  have h1 : ∀ i l, ∃ c : ℝ, 0 < c ∧ (1 ≤ len i → ∀ P ∈ A, ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => P L {ω | ¬ ∀ S,
      Fits lam len hgt ρ G (r * L) (w L ω) ε S → S.Near hgt G (w L ω) (Real.exp (-(10 * bL (√(L:ℝ)) L))) →
      (∀ s, Pos L ω (S.t s) (S.c s)) → Sep S →
      ((far S hgt (w L ω) i (K l) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (r * L : ℕ)}) atTop (𝓝 0)) := fun i l => by
    by_cases hi : 1 ≤ len i
    · obtain ⟨c, h1, h2⟩ := hF i hi l
      exact ⟨c, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose c hc hcL using h1
  obtain ⟨d, hd, hdS⟩ := compact_rates (n := n) (w := w) (len := len) (hgt := hgt) hK hc
  refine ⟨d, hd, fun P hPA h hh hh' => ?_⟩
  have g1 : Tendsto (fun L : ℕ => h L + √(L:ℝ)) atTop atTop := hh.atTop_add_atTop s1
  have g2 : Tendsto (fun L : ℕ => (h L + √(L:ℝ)) / L) atTop (𝓝 0) := by simpa [add_div] using hh'.add s2
  obtain ⟨k1, k2, k3⟩ := fixed_scales g1 g2
  obtain ⟨S, h2, h3⟩ := fixed_of_rates (h := fun L => 10 * bL (h L + √(L:ℝ)) L) (Pos := Pos) (K := K) (c := c) hr hD
    (hS P hPA _ k1 k2) fun i hi l κ hκ => by
      obtain ⟨ε, h4, h5⟩ := hcL i l hi P hPA κ hκ
      refine ⟨ε, h4, tendsto_sub h5 ?_⟩
      filter_upwards [hh.eventually_ge_atTop 0] with L hL ω hω h6
      refine hω fun S a1 a2 => h6 S a1 (a2.mono (Real.exp_le_exp.2 ?_))
      simp only [bL]
      linarith
  refine ⟨S, h2.mono ?_, hdS P S h3⟩
  filter_upwards [k3] with L hL
  linarith [Real.sqrt_nonneg (L:ℝ)]

/-- **Theorem 6.2 with exponents that do not depend on h**, for one law: `fixed_family` with A = {P}. -/
theorem fixed_uniform (hr : 0 < r) (hD : Dn lam len ρ) {K : ℕ → Set X}
    (hK : ∀ C : Set X, IsCompact C → C ⊆ G \ E → ∃ m, C ⊆ ⋃ l ≤ m, K l)
    (hS : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => P L {ω | ¬ ∃ S, Fits lam len hgt ρ G (r * L) (w L ω) ε S ∧
        S.Near hgt G (w L ω) (Real.exp (-h L)) ∧ (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0))
    (hF : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) → ∀ i, 1 ≤ len i → ∀ l,
      ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => P L {ω | ¬ ∀ S,
        Fits lam len hgt ρ G (r * L) (w L ω) ε S → S.Near hgt G (w L ω) (Real.exp (-(10 * bL (h L) L))) →
        (∀ s, Pos L ω (S.t s) (S.c s)) → Sep S →
        ((far S hgt (w L ω) i (K l) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ι → Set X → ℝ, (∀ i C, 0 < c i C) ∧ ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings len X (n L ω), Strong P r lam len hgt ρ G w Pos h S ∧
        ∀ i, ∀ C : Set X, IsCompact C → C ⊆ G \ E →
          Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i C (Real.exp (-c i C * L))}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h1⟩ := fixed_family (A := {P}) (Pos := Pos) hr hD hK (fun _ hQ => mem_singleton_iff.1 hQ ▸ hS) fun i hi l =>
    let ⟨c, h1, h2⟩ := hF _ sqrt_scale.1 sqrt_scale.2 i hi l
    ⟨c, h1, fun _ hQ => mem_singleton_iff.1 hQ ▸ h2⟩
  exact ⟨c, hc, h1 P rfl⟩

/-- **Theorem 6.1, both parts, with given exponents, from the strings over the pieces** (13b_precision.tex:5-15, 325-353; rational
easy-plane angles).  The strings over the piece J can be chosen, for every finite T and every δ > 0, with a deviation at most
e^{-c_J L}, where c_J ≥ c(x) for all x ∈ J.  Then the strings of Theorem 6.1 can be chosen such that for every set K of centres
and every c₀ ≤ c on K, with probability tending to one, all strings with centre in K have a deviation at most e^{-c₀L}. -/
theorem exp_of_rates (hr : 0 < r) (hw : RootsTo P (fun L => r * L) w (strP lam len hgt ρ)) (hD : Dn lam len ρ)
    (hG0 : lam (frontier G) = 0) {𝒥 : Set (Set X)} (h𝒥 : Exhausts lam len ρ G 𝒥) {c : X → ℝ}
    (hP : ∀ J ∈ 𝒥, ∃ cJ : ℝ, 0 < cJ ∧ (∀ x ∈ J, c x ≤ cJ) ∧ ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | ¬ ∃ S, OnPiece lam len hgt ρ T J (r * L) (w L ω) (Real.exp (-cJ * L)) δ S ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0))
    (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings len X (n L ω), Strong P r lam len hgt ρ G w Pos h S ∧ ∀ (K : Set X) (c₀ : ℝ), (∀ x ∈ K, c₀ ≤ c x) →
      Tendsto (fun L => P L {ω | ¬ ∀ i, (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c₀ * L))}) atTop (𝓝 0) := by
  -- the additional property of one string: its deviation is at most e^{-c(x)L}, x the centre
  let Φ : ∀ L ω (i : ι), X → (Fin (len i) → Fin (n L ω)) → Prop := fun L ω i x a => Pos L ω i x ∧
    ∀ k, ∃ q, w L ω (a k) = some q ∧ dist q (x, hgt i (k+1)) ≤ Real.exp (-c x * L)
  obtain ⟨S, h1, h2⟩ := exists_strings_with (Q := fun _ L ω S => S.Near hgt G (w L ω) (Real.exp (-h L)) ∧
    (∀ s, Φ L ω (S.t s) (S.c s) (S.a s)) ∧ Sep S) hr hD (fun _ _ _ _ _ _ h => h) fun _ ε hε =>
      fits_of_pieces (tendsto_id.const_mul_atTop' hr) hw hD hG0 h𝒥 (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh)
        (Φ := Φ) (fun J hJ T hT δ hδ => by
          obtain ⟨cJ, h1, h2, h3⟩ := hP J hJ
          refine tendsto_sub (h3 T hT δ hδ) ?_
          filter_upwards [hh'.eventually (gt_mem_nhds h1), eventually_gt_atTop 0] with L hL hL0 ω hω
          rintro ⟨S, h4, h5, h6⟩
          rw [div_lt_iff₀ (by exact_mod_cast hL0)] at hL
          refine hω ⟨S, h4.mono (Real.exp_le_exp.2 (by linarith)) le_rfl, fun s => ⟨h5 s, fun k => ?_⟩, h6⟩
          obtain ⟨q, h7, -, h8⟩ := h4.near s k
          exact ⟨q, h7, h8.trans (Real.exp_le_exp.2 (by nlinarith [h2 _ (h4.typ s).2, Nat.cast_nonneg (α := ℝ) L]))⟩) hε
  refine ⟨S, ⟨h1, tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h3 => hω h3.1),
    tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h3 => hω fun s => (h3.2.1 s).1),
    tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h3 => hω h3.2.2)⟩, fun K c₀ hK =>
    tendsto_sub (h2 0) (Eventually.of_forall fun L ω hω h5 => hω ?_)⟩
  rintro _ s rfl hs k
  obtain ⟨q, h6, h7⟩ := (h5.2.1 s).2 k
  exact ⟨q, h6, h7.trans (Real.exp_le_exp.2 (by nlinarith [hK _ hs, Nat.cast_nonneg (α := ℝ) L]))⟩

end General

section Intervals
variable {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {len : ι → ℕ} {hgt : ι → ℕ → Z}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)} {r : ℕ}

/-- **Theorem 6.2 on the line with exponents that depend neither on h nor on the law** (Δ = 1 and irrational easy-plane angles).
A is a set of laws of the same samples.  `hP`: Theorem 6.1 for one interval of centres.  `hF`: the loss of few strings of one type
over one compact interval on the second scale for h_L = √L, with one exponent for all laws in A. -/
theorem fixed_line_family {ρ : ι → ℝ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (ℝ × Z)} {Pos : ∀ L, Ω L → ι → ℝ → Prop} (e : Ends)
    {A : Set (∀ L, Measure (Ω L))} (hr : 0 < r) (hw : ∀ P ∈ A, RootsTo P (fun L => r * L) w (strP volume len hgt ρ))
    (hD : Dn volume len ρ)
    (hP : ∀ P ∈ A, ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) → ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      Icc x₁ x₂ ⊆ halfR e \ {0} → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | ¬ ∃ S, OnPiece volume len hgt ρ T (Ioo x₁ x₂) (r * L) (w L ω) (Real.exp (-h L)) δ S ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0))
    (hF : ∀ i, 1 ≤ len i → ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR e \ {0} → ∃ c : ℝ, 0 < c ∧ ∀ P ∈ A, ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => P L {ω | ¬ ∀ S, Fits volume len hgt ρ (halfR e) (r * L) (w L ω) ε S →
        S.Near hgt (halfR e) (w L ω) (Real.exp (-(10 * bL (√(L:ℝ)) L))) → (∀ s, Pos L ω (S.t s) (S.c s)) → Sep S →
        ((far S hgt (w L ω) i (Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ι → Set ℝ → ℝ, (∀ i K, 0 < c i K) ∧ ∀ P ∈ A, ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
      Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings len ℝ (n L ω), Strong P r volume len hgt ρ (halfR e) w Pos h S ∧
        ∀ i, ∀ K : Set ℝ, IsCompact K → K ⊆ halfR e \ {0} →
          Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c i K * L))}) atTop (𝓝 0) := by
  obtain ⟨a, b, h1, h2⟩ := intervals_line e
  exact fixed_family hr hD (K := fun l => Icc (a l) (b l))
    (fun C hC hCG => compact_cover (A := halfR e \ {0})
      (fun x hx => let ⟨l, hl⟩ := h2 x hx; ⟨l, Filter.mem_of_superset (isOpen_Ioo.mem_nhds hl) Ioo_subset_Icc_self⟩) hC hCG)
    (fun P hPA h hh hh' ε hε => fits_of_pieces (tendsto_id.const_mul_atTop' hr) (hw P hPA) hD (halfR_null e) (exhausts_line e hD)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh) (Φ := fun L ω i x _ => Pos L ω i x)
      (fun _ ⟨x₁, x₂, g1, g2, g3⟩ => g3 ▸ hP P hPA h hh hh' x₁ x₂ g1 g2) hε)
    fun i hi l => hF i hi (a l) (b l) (h1 l).1 (h1 l).2

/-- **Theorem 6.2 on the line with exponents that do not depend on h**, for one law: `fixed_line_family` with A = {P}. -/
theorem fixed_line_uniform {ρ : ι → ℝ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (ℝ × Z)} {Pos : ∀ L, Ω L → ι → ℝ → Prop} (e : Ends)
    (hr : 0 < r) (hw : RootsTo P (fun L => r * L) w (strP volume len hgt ρ)) (hD : Dn volume len ρ)
    (hP : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) → ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      Icc x₁ x₂ ⊆ halfR e \ {0} → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | ¬ ∃ S, OnPiece volume len hgt ρ T (Ioo x₁ x₂) (r * L) (w L ω) (Real.exp (-h L)) δ S ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0))
    (hF : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) → ∀ i, 1 ≤ len i → ∀ x₁ x₂ : ℝ,
      x₁ < x₂ → Icc x₁ x₂ ⊆ halfR e \ {0} → ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun L => P L {ω | ¬ ∀ S, Fits volume len hgt ρ (halfR e) (r * L) (w L ω) ε S →
          S.Near hgt (halfR e) (w L ω) (Real.exp (-(10 * bL (h L) L))) → (∀ s, Pos L ω (S.t s) (S.c s)) → Sep S →
          ((far S hgt (w L ω) i (Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ι → Set ℝ → ℝ, (∀ i K, 0 < c i K) ∧ ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings len ℝ (n L ω), Strong P r volume len hgt ρ (halfR e) w Pos h S ∧
        ∀ i, ∀ K : Set ℝ, IsCompact K → K ⊆ halfR e \ {0} →
          Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c i K * L))}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h1⟩ := fixed_line_family (A := {P}) (Pos := Pos) e hr (fun _ hQ => mem_singleton_iff.1 hQ ▸ hw) hD
    (fun _ hQ => mem_singleton_iff.1 hQ ▸ hP) fun i hi x₁ x₂ hx hI =>
      let ⟨c, h1, h2⟩ := hF _ sqrt_scale.1 sqrt_scale.2 i hi x₁ x₂ hx hI
      ⟨c, h1, fun _ hQ => mem_singleton_iff.1 hQ ▸ h2⟩
  exact ⟨c, hc, h1 P rfl⟩

/-- **Theorem 6.2 on the circle with exponents that depend neither on h nor on the law** (Δ > 1), as `fixed_line_family`. -/
theorem fixed_circle_family {ρ : ι → Circ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (Circ × Z)} {Pos : ∀ L, Ω L → ι → Circ → Prop}
    (e : Ends) {A : Set (∀ L, Measure (Ω L))} (hr : 0 < r)
    (hw : ∀ P ∈ A, RootsTo P (fun L => r * L) w (strP volume len hgt ρ)) (hD : Dn volume len ρ)
    (hP : ∀ P ∈ A, ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) → ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) → (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC e →
      ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | ¬ ∃ S,
        OnPiece volume len hgt ρ T ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) (r * L) (w L ω) (Real.exp (-h L)) δ S ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0))
    (hF : ∀ i, 1 ≤ len i → ∀ x₁ x₂ : ℝ, x₁ < x₂ → (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) →
      (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC e → ∃ c : ℝ, 0 < c ∧ ∀ P ∈ A, ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun L => P L {ω | ¬ ∀ S, Fits volume len hgt ρ (halfC e) (r * L) (w L ω) ε S →
          S.Near hgt (halfC e) (w L ω) (Real.exp (-(10 * bL (√(L:ℝ)) L))) → (∀ s, Pos L ω (S.t s) (S.c s)) → Sep S →
          ((far S hgt (w L ω) i ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤
            κ * (r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ι → Set Circ → ℝ, (∀ i K, 0 < c i K) ∧ ∀ P ∈ A, ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
      Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings len Circ (n L ω), Strong P r volume len hgt ρ (halfC e) w Pos h S ∧
        ∀ i, ∀ K : Set Circ, IsCompact K → K ⊆ halfC e \ {0, ((π:ℝ) : Circ)} →
          Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c i K * L))}) atTop (𝓝 0) := by
  obtain ⟨a, b, h1, h2⟩ := intervals_circle e
  exact fixed_family hr hD (K := fun l => (fun x : ℝ => (x : Circ)) '' Icc (a l) (b l))
    (fun C hC hCG => compact_cover (A := halfC e \ {0, ((π:ℝ) : Circ)}) (fun x hx => let ⟨l, hl⟩ := h2 x hx; ⟨l,
      Filter.mem_of_superset ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).mem_nhds hl) (image_mono Ioo_subset_Icc_self)⟩)
      hC hCG)
    (fun P hPA h hh hh' ε hε => fits_of_pieces (tendsto_id.const_mul_atTop' hr) (hw P hPA) hD (halfC_null e)
      (exhausts_circle e hD) (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh) (Φ := fun L ω i x _ => Pos L ω i x)
      (fun _ ⟨x₁, x₂, g1, g2, g3, g4⟩ => g4 ▸ hP P hPA h hh hh' x₁ x₂ g1 g2 g3) hε)
    fun i hi l => hF i hi (a l) (b l) (h1 l).1 (h1 l).2.1 (h1 l).2.2

/-- **Theorem 6.2 on the circle with exponents that do not depend on h** (Δ > 1), for one law. -/
theorem fixed_circle_uniform {ρ : ι → Circ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (Circ × Z)} {Pos : ∀ L, Ω L → ι → Circ → Prop}
    (e : Ends) (hr : 0 < r) (hw : RootsTo P (fun L => r * L) w (strP volume len hgt ρ)) (hD : Dn volume len ρ)
    (hP : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) → ∀ x₁ x₂ : ℝ, x₁ < x₂ →
      (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) → (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC e →
      ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | ¬ ∃ S,
        OnPiece volume len hgt ρ T ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) (r * L) (w L ω) (Real.exp (-h L)) δ S ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0))
    (hF : ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) → ∀ i, 1 ≤ len i → ∀ x₁ x₂ : ℝ,
      x₁ < x₂ → (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) → (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC e →
      ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun L => P L {ω | ¬ ∀ S, Fits volume len hgt ρ (halfC e) (r * L) (w L ω) ε S →
          S.Near hgt (halfC e) (w L ω) (Real.exp (-(10 * bL (h L) L))) → (∀ s, Pos L ω (S.t s) (S.c s)) → Sep S →
          ((far S hgt (w L ω) i ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤
            κ * (r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ι → Set Circ → ℝ, (∀ i K, 0 < c i K) ∧ ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings len Circ (n L ω), Strong P r volume len hgt ρ (halfC e) w Pos h S ∧
        ∀ i, ∀ K : Set Circ, IsCompact K → K ⊆ halfC e \ {0, ((π:ℝ) : Circ)} →
          Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c i K * L))}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h1⟩ := fixed_circle_family (A := {P}) (Pos := Pos) e hr (fun _ hQ => mem_singleton_iff.1 hQ ▸ hw) hD
    (fun _ hQ => mem_singleton_iff.1 hQ ▸ hP) fun i hi x₁ x₂ hx hI hI' =>
      let ⟨c, h1, h2⟩ := hF _ sqrt_scale.1 sqrt_scale.2 i hi x₁ x₂ hx hI hI'
      ⟨c, h1, fun _ hQ => mem_singleton_iff.1 hQ ▸ h2⟩
  exact ⟨c, hc, h1 P rfl⟩

/-- **Theorem 6.1, both parts, on the line with exponents c_K that depend neither on h, nor on the type, nor on the law**
(rational easy-plane angles).  A is a set of laws of the same samples.  `hP`: for every compact interval [x₁,x₂] there is c > 0
such that, for every law in A, strings with a deviation at most e^{-cL} exist over all intervals inside (x₁,x₂). -/
theorem exp_line_family {ρ : ι → ℝ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (ℝ × Z)} {Pos : ∀ L, Ω L → ι → ℝ → Prop} (e : Ends)
    {A : Set (∀ L, Measure (Ω L))} (hr : 0 < r) (hw : ∀ P ∈ A, RootsTo P (fun L => r * L) w (strP volume len hgt ρ))
    (hD : Dn volume len ρ)
    (hP : ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR e \ {0} → ∃ c : ℝ, 0 < c ∧ ∀ P ∈ A, ∀ y₁ y₂ : ℝ, y₁ < y₂ →
      Icc y₁ y₂ ⊆ Ioo x₁ x₂ → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | ¬ ∃ S, OnPiece volume len hgt ρ T (Ioo y₁ y₂) (r * L) (w L ω) (Real.exp (-c * L)) δ S ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0)) :
    ∃ c : Set ℝ → ℝ, (∀ K, 0 < c K) ∧ ∀ P ∈ A, ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings len ℝ (n L ω), Strong P r volume len hgt ρ (halfR e) w Pos h S ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ halfR e \ {0} →
          Tendsto (fun L => P L {ω | ¬ ∀ i, (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c K * L))}) atTop (𝓝 0) := by
  classical
  obtain ⟨a, b, h1, h2⟩ := intervals_line e
  choose c hc hcP using fun l => hP (a l) (b l) (h1 l).1 (h1 l).2
  -- the first interval that contains x, and the smallest exponent up to it
  let lam : ℝ → ℕ := fun x => sInf {l | x ∈ Ioo (a l) (b l)}
  let cm : ℕ → ℝ := fun m => (Finset.range (m+1)).inf' ⟨0, by simp⟩ c
  have hcm : ∀ m, 0 < cm m := fun m => (Finset.lt_inf'_iff _).2 fun l _ => hc l
  have hcm1 : ∀ m l, l ≤ m → cm m ≤ c l := fun m l hl => Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  have hcm2 : ∀ m m', m ≤ m' → cm m' ≤ cm m := fun m m' h => (Finset.le_inf'_iff _ _).2 fun l hl =>
    hcm1 m' l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans h)
  have hlam : ∀ x l, x ∈ Ioo (a l) (b l) → x ∈ Ioo (a (lam x)) (b (lam x)) := fun x l h =>
    Nat.sInf_mem (s := {l | x ∈ Ioo (a l) (b l)}) ⟨l, h⟩
  let V : ℕ → Set ℝ := fun l => Ioo (a l) (b l) \ ⋃ l' : Fin l, Icc (a l') (b l')
  have hV : ∀ V' ∈ range V, IsOpen V' ∧ V' ⊆ halfR e := by
    rintro _ ⟨l, rfl⟩
    exact ⟨isOpen_Ioo.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_Icc),
      fun x hx => ((h1 l).2 (Ioo_subset_Icc_self hx.1)).1⟩
  have hcov : ∀ᵐ x : ℝ, x ∈ halfR e → ∃ V' ∈ range V, x ∈ V' := by
    have h3 : ({0} ∪ ⋃ l, ({a l, b l} : Set ℝ)).Countable :=
      (countable_singleton _).union (countable_iUnion fun l => (toFinite _).countable)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h3.measure_zero volume)] with x hx hxG
    obtain ⟨l, hl⟩ := h2 x ⟨hxG, fun h => hx (Or.inl h)⟩
    refine ⟨_, ⟨lam x, rfl⟩, hlam x l hl, fun h4 => ?_⟩
    obtain ⟨l', h5⟩ := mem_iUnion.1 h4
    have h6 : x ≠ a l' := fun h => hx (Or.inr (mem_iUnion.2 ⟨l', Or.inl h⟩))
    have h7 : x ≠ b l' := fun h => hx (Or.inr (mem_iUnion.2 ⟨l', Or.inr h⟩))
    exact Nat.notMem_of_lt_sInf l'.2 ⟨lt_of_le_of_ne h5.1 h6.symm, lt_of_le_of_ne h5.2 h7⟩
  -- the exponents of the compact sets
  have hd : ∀ K : Set ℝ, ∃ d : ℝ, 0 < d ∧ (IsCompact K → K ⊆ halfR e \ {0} → ∀ x ∈ K, d ≤ cm (lam x)) := fun K => by
    by_cases h : IsCompact K ∧ K ⊆ halfR e \ {0}
    · obtain ⟨m, hm⟩ := compact_cover (K := fun l => Ioo (a l) (b l)) (A := halfR e \ {0})
        (fun x hx => let ⟨l, hl⟩ := h2 x hx; ⟨l, isOpen_Ioo.mem_nhds hl⟩) h.1 h.2
      refine ⟨cm m, hcm m, fun _ _ x hx => hcm2 _ _ ?_⟩
      obtain ⟨l, h3, h4⟩ := mem_iUnion₂.1 (hm hx)
      exact (Nat.sInf_le h4).trans h3
    · exact ⟨1, one_pos, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  choose d hd hdK using hd
  refine ⟨d, hd, fun P hPA h hh hh' => ?_⟩
  obtain ⟨S, h3, h4⟩ := exp_of_rates (c := fun x => cm (lam x)) hr (hw P hPA) hD (halfR_null e)
    (exhausts_line_of e hD hV hcov) (by
    rintro _ ⟨y₁, y₂, h3, ⟨_, ⟨l, rfl⟩, h4⟩, rfl⟩
    refine ⟨c l, hc l, fun x hx => hcm1 _ _ ?_, hcP l P hPA y₁ y₂ h3 fun x hx => (h4 hx).1⟩
    by_contra h5
    have h6 := h4 (Ioo_subset_Icc_self hx)
    exact h6.2 (mem_iUnion.2 ⟨⟨lam x, not_le.1 h5⟩, Ioo_subset_Icc_self (hlam x l h6.1)⟩)) hh hh'
  exact ⟨S, h3, fun K hK hKG => h4 K _ (hdK K hK hKG)⟩

/-- **Theorem 6.1, both parts, on the line with exponents c_K that depend neither on h nor on the type**, for one law:
`exp_line_family` with A = {P}. -/
theorem exp_line_uniform {ρ : ι → ℝ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (ℝ × Z)} {Pos : ∀ L, Ω L → ι → ℝ → Prop} (e : Ends)
    (hr : 0 < r) (hw : RootsTo P (fun L => r * L) w (strP volume len hgt ρ)) (hD : Dn volume len ρ)
    (hP : ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR e \ {0} → ∃ c : ℝ, 0 < c ∧ ∀ y₁ y₂ : ℝ, y₁ < y₂ → Icc y₁ y₂ ⊆ Ioo x₁ x₂ →
      ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | ¬ ∃ S, OnPiece volume len hgt ρ T (Ioo y₁ y₂) (r * L) (w L ω) (Real.exp (-c * L)) δ S ∧
        (∀ s, Pos L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0)) :
    ∃ c : Set ℝ → ℝ, (∀ K, 0 < c K) ∧ ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings len ℝ (n L ω), Strong P r volume len hgt ρ (halfR e) w Pos h S ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ halfR e \ {0} →
          Tendsto (fun L => P L {ω | ¬ ∀ i, (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c K * L))}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h1⟩ := exp_line_family (A := {P}) (Pos := Pos) e hr (fun _ hQ => mem_singleton_iff.1 hQ ▸ hw) hD
    fun x₁ x₂ hx hI => let ⟨c, h1, h2⟩ := hP x₁ x₂ hx hI
      ⟨c, h1, fun _ hQ => mem_singleton_iff.1 hQ ▸ h2⟩
  exact ⟨c, hc, h1 P rfl⟩

end Intervals

#print axioms fixed_of_rates
#print axioms compact_rates
#print axioms fixed_family
#print axioms fixed_uniform
#print axioms fixed_line_family
#print axioms fixed_line_uniform
#print axioms fixed_circle_family
#print axioms fixed_circle_uniform
#print axioms exp_of_rates
#print axioms exp_line_family
#print axioms exp_line_uniform
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
