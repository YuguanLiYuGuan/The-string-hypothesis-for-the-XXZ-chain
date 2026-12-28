import AnnalsGibbs.ClaudeTBAAsg

/-!
Theorem A(ii), "Assignment of individual roots" (13_matching.tex, end): the counting argument for one root configuration.

If finitely many open sets contain at least the number of roots prescribed by the limiting measure, up to a small fraction, and
the total number of roots is not too large, then disjoint strings contain all but a small fraction of the roots over G, the
members are close to their ideal positions, and the centre measures are close to ρ_i dx.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function

namespace XXZ.AnnalsGibbs.TBA.Asg
open Raw

/-- The strings S satisfy the three statements of Theorem A(ii) up to the error ε, for a configuration w and the normalization N:
every member lies over G within ε of its ideal position; at most εN roots are outside the strings (the lifts in the open reflected
half are not counted); for every type i the centre measure N⁻¹ Σ_s δ_{c_s} differs from ρ_i dλ on G by at most ε in the bounded
Lipschitz distance. -/
structure Fits {X Z ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] [MeasurableSpace X] (lam : Measure X) (len : ι → ℕ)
    (hgt : ι → ℕ → Z) (ρ : ι → X → ℝ) (G : Set X) (N : ℕ) {n : ℕ} (w : Fin n → Option (X × Z)) (ε : ℝ) (S : Strings len X n) :
    Prop where
  near : S.Near hgt G w ε
  rest : ((S.rest G w).ncard : ℝ) ≤ ε * N
  cen : ∀ i, 1 ≤ len i → ∀ f : X → ℝ, LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
    |S.sum i f / N - ∫ x in G, f x * ρ i x ∂lam| ≤ ε

/-! ### The centre measures -/

/-- Rounding: ⌊N(J-δ)⌋₊/N differs from J ≥ 0 by at most 2δ if N ≥ 1/δ. -/
theorem floor_err {J δ : ℝ} (hJ : 0 ≤ J) (hδ : 0 < δ) {N : ℕ} (hN : 1 / δ ≤ N) :
    J - 2 * δ ≤ (⌊(N:ℝ) * (J - δ)⌋₊ : ℝ) / N ∧ (⌊(N:ℝ) * (J - δ)⌋₊ : ℝ) / N ≤ J := by
  have h0 : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have h1 : 1 ≤ δ * N := by rwa [div_le_iff₀ hδ, mul_comm] at hN
  constructor
  · rw [le_div_iff₀ h0]
    have h2 := Nat.lt_floor_add_one ((N:ℝ) * (J - δ))
    nlinarith
  · rw [div_le_iff₀ h0]
    refine (Nat.cast_le.2 (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (sub_le_self J hδ.le) h0.le))).trans ?_
    refine (Nat.floor_le (mul_nonneg h0.le hJ)).trans (le_of_eq (mul_comm _ _))

section Centre
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {lam : Measure X} {G : Set X}

theorem abs_int_le {f g : X → ℝ} {μ : Measure X} (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    |∫ x, f x ∂μ| ≤ ∫ x, g x ∂μ := by
  have h1 := norm_integral_le_of_norm_le (f := f) hg h
  rwa [Real.norm_eq_abs] at h1

/-- The error of a sum over the centres of small pieces. -/
theorem cen_err {A : Finset ℕ} {I : ℕ → Set X} {c : ℕ → X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hI : ∀ a ∈ A, IsOpen (I a) ∧ I a ⊆ G ∧ c a ∈ I a ∧ ∀ x ∈ I a, dist x (c a) ≤ δ) (hd : Pairwise (Disjoint on I)) {ρ : X → ℝ}
    (hi : Integrable ρ lam) (h0 : ∀ᵐ x ∂lam, 0 ≤ ρ x) {y : ℕ → ℝ} {η : ℝ} (hy : ∀ a ∈ A, |y a - ∫ x in I a, ρ x ∂lam| ≤ η)
    {f : X → ℝ} (hf : LipschitzWith 1 f) (hf1 : ∀ x, |f x| ≤ 1) :
    |∑ a ∈ A, y a * f (c a) - ∫ x in G, f x * ρ x ∂lam| ≤
      A.card * η + δ * ∫ x in G, ρ x ∂lam + (∫ x in G, ρ x ∂lam - ∑ a ∈ A, ∫ x in I a, ρ x ∂lam) := by
  have hm : ∀ a ∈ A, MeasurableSet (I a) := fun a ha => (hI a ha).1.measurableSet
  have hfi : Integrable (fun x => f x * ρ x) lam :=
    hi.bdd_mul (c := 1) hf.continuous.aestronglyMeasurable (Eventually.of_forall fun x => hf1 x)
  set U : Set X := ⋃ a ∈ A, I a with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion A hm
  have hUG : U ⊆ G := iUnion₂_subset fun a ha => (hI a ha).2.1
  have e1 : ∫ x in U, f x * ρ x ∂lam = ∑ a ∈ A, ∫ x in I a, f x * ρ x ∂lam :=
    integral_biUnion_finset A hm (fun a _ b _ hab => hd hab) fun a _ => hfi.integrableOn
  have e2 : ∫ x in U, ρ x ∂lam = ∑ a ∈ A, ∫ x in I a, ρ x ∂lam :=
    integral_biUnion_finset A hm (fun a _ b _ hab => hd hab) fun a _ => hi.integrableOn
  have e3 := setIntegral_sdiff hUm hfi.integrableOn hUG
  have e4 := setIntegral_sdiff hUm hi.integrableOn hUG
  rw [e1] at e3
  rw [e2] at e4
  -- the part outside the pieces
  have h1 : |∫ x in G \ U, f x * ρ x ∂lam| ≤ ∫ x in G \ U, ρ x ∂lam := by
    refine abs_int_le hi.integrableOn (ae_restrict_of_ae (h0.mono fun x hx => ?_))
    rw [abs_mul, abs_of_nonneg hx]
    exact mul_le_of_le_one_left hx (hf1 x)
  -- one piece
  have h2 : ∀ a ∈ A, |y a * f (c a) - ∫ x in I a, f x * ρ x ∂lam| ≤ η + δ * ∫ x in I a, ρ x ∂lam := by
    intro a ha
    have h3 : |∫ x in I a, (f (c a) * ρ x - f x * ρ x) ∂lam| ≤ ∫ x in I a, δ * ρ x ∂lam := by
      refine abs_int_le (hi.integrableOn.const_mul δ) ?_
      filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem (hm a ha)] with x hx hxI
      rw [← sub_mul, abs_mul, abs_of_nonneg hx]
      refine mul_le_mul_of_nonneg_right ?_ hx
      have h4 := hf.dist_le_mul (c a) x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm] at h4
      exact h4.trans ((hI a ha).2.2.2 x hxI)
    rw [integral_sub (hi.integrableOn.const_mul _) hfi.integrableOn, integral_const_mul, integral_const_mul] at h3
    have h5 : y a * f (c a) - ∫ x in I a, f x * ρ x ∂lam =
        (y a - ∫ x in I a, ρ x ∂lam) * f (c a) + (f (c a) * ∫ x in I a, ρ x ∂lam - ∫ x in I a, f x * ρ x ∂lam) := by ring
    rw [h5]
    refine (abs_add_le _ _).trans (add_le_add ?_ h3)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 _)).trans (hy a ha)
  have h3 : ∑ a ∈ A, y a * f (c a) - ∫ x in G, f x * ρ x ∂lam =
      ∑ a ∈ A, (y a * f (c a) - ∫ x in I a, f x * ρ x ∂lam) - ∫ x in G \ U, f x * ρ x ∂lam := by
    rw [Finset.sum_sub_distrib, e3]; ring
  have h4 : ∑ a ∈ A, |y a * f (c a) - ∫ x in I a, f x * ρ x ∂lam| ≤ A.card * η + δ * ∑ a ∈ A, ∫ x in I a, ρ x ∂lam := by
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h5 : 0 ≤ ∫ x in G \ U, ρ x ∂lam := setIntegral_nonneg_of_ae h0
  have h6 : δ * ∑ a ∈ A, ∫ x in I a, ρ x ∂lam ≤ δ * ∫ x in G, ρ x ∂lam := mul_le_mul_of_nonneg_left (by linarith) hδ
  rw [h3]
  refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (h4.trans (by linarith)))
    (h1.trans (le_of_eq e4)))

end Centre

/-! ### Assigning the roots -/

theorem sum_Icc_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, f k = ∑ k : Fin n, f (k+1) := by
  rw [← Finset.sum_range fun k => f (k+1)]
  refine (Finset.sum_nbij' (fun r => r+1) (fun k => k-1) ?_ ?_ ?_ ?_ ?_).symm
  · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro r _; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro r _; rfl

section Place
variable {X Z ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] {len : ι → ℕ} {hgt : ι → ℕ → Z} {G : Set X} {n : ℕ}
  {w : Fin n → Option (X × Z)}

open Classical in
theorem mult_fin (i : ι) (z : Z) : (mult len hgt i {z} : ℝ) = ∑ k : Fin (len i), if hgt i (k + 1) = z then (1:ℝ) else 0 := by
  have h : (mult len hgt i {z} : ℝ) = ∑ k ∈ Finset.Icc 1 (len i), if hgt i k = z then (1:ℝ) else 0 := by
    unfold mult
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : hgt i k = z <;> simp [h]
  rw [h, sum_Icc_fin]

open Classical in
/-- Let q i a strings of type i be requested in the piece I_a, with the centre c_a.  If every rectangle I_a × O_z contains at
least as many roots as there are requested members at the height z, all requests can be met with disjoint strings. -/
theorem place {S : Finset ι} (hS : ∀ i ∈ S, 1 ≤ len i) {A : Finset ℕ} {I : ℕ → Set X} {c : ℕ → X} {ε : ℝ}
    (hI : ∀ a ∈ A, I a ⊆ G ∧ c a ∈ I a ∧ ∀ x ∈ I a, dist x (c a) ≤ ε) (hd : Pairwise (Disjoint on I))
    {H : Set Z} (hH : ∀ i ∈ S, ∀ k ∈ Finset.Icc 1 (len i), hgt i k ∈ H) {O : Z → Set Z} (hO : ∀ z ∈ H, ∀ y ∈ O z, dist y z ≤ ε)
    (hOd : H.PairwiseDisjoint O) (q : ι → ℕ → ℕ)
    (hq : ∀ a ∈ A, ∀ z ∈ H, ∑ i ∈ S, (q i a : ℝ) * mult len hgt i {z} ≤ hits w (I a ×ˢ O z)) :
    ∃ s : Strings len X n, s.Near hgt G w ε ∧ ∑ j, (len (s.t j) : ℝ) = ∑ a ∈ A, ∑ i ∈ S, (q i a : ℝ) * len i ∧
      ∀ i f, s.sum i f = if i ∈ S then ∑ a ∈ A, (q i a : ℝ) * f (c a) else 0 := by
  obtain ⟨m, t, u, hmem, hsum⟩ := requests S A q
  let g : (Σ s : Fin m, Fin (len (t s))) → ℕ × Z := fun p => (u p.1, hgt (t p.1) (p.2 + 1))
  let T : ℕ × Z → Set (Fin n) := fun b => {i | ∃ q ∈ I b.1 ×ˢ O b.2, w i = some q}
  have hk : ∀ p : (Σ s : Fin m, Fin (len (t s))), hgt (t p.1) (p.2 + 1) ∈ H := fun p =>
    hH _ (hmem p.1).1 _ (by rw [Finset.mem_Icc]; have := p.2.2; omega)
  obtain ⟨φ, hφ, hφT⟩ := choose_inj g T (fun p p' hne => by
    rw [Set.disjoint_left]
    rintro i ⟨q1, h1, h2⟩ ⟨q2, h3, h4⟩
    have h5 : q1 = q2 := Option.some.inj (h2.symm.trans h4)
    subst h5
    by_cases hu : u p.1 = u p'.1
    · have hz : hgt (t p.1) (p.2 + 1) ≠ hgt (t p'.1) (p'.2 + 1) := fun h => hne (Prod.ext hu h)
      exact Set.disjoint_left.1 (hOd (hk p) (hk p') hz) h1.2 h3.2
    · exact Set.disjoint_left.1 (hd hu) h1.1 h3.1) (fun p₀ => by
    set z := hgt (t p₀.1) (p₀.2 + 1) with hz
    have h1 : ({p | g p = g p₀}.ncard : ℝ) = ∑ i ∈ S, (q i (u p₀.1) : ℝ) * mult len hgt i {z} := by
      have h2 : ({p | g p = g p₀}.ncard : ℝ) = ∑ p, if g p = g p₀ then (1:ℝ) else 0 := by
        rw [Finset.sum_boole, ncard_eq_toFinset_card']
        congr 2
        ext p; simp
      have h3 : ∀ s : Fin m, (∑ k : Fin (len (t s)), if g ⟨s, k⟩ = g p₀ then (1:ℝ) else 0) =
          if u s = u p₀.1 then (mult len hgt (t s) {z} : ℝ) else 0 := by
        intro s
        by_cases hu : u s = u p₀.1
        · rw [ite_eq_left hu, mult_fin]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h4 : g ⟨s, k⟩ = g p₀ ↔ hgt (t s) (k + 1) = z := ⟨fun h => (Prod.ext_iff.1 h).2, fun h => Prod.ext hu h⟩
          by_cases h5 : hgt (t s) (k + 1) = z
          · rw [ite_eq_left h5, ite_eq_left (h4.2 h5)]
          · rw [ite_eq_right h5, ite_eq_right (fun h => h5 (h4.1 h))]
        · rw [ite_eq_right hu]
          exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hu (Prod.ext_iff.1 h).1
      rw [h2, Fintype.sum_sigma, Finset.sum_congr rfl fun s _ => h3 s,
        hsum fun i a => if a = u p₀.1 then (mult len hgt i {z} : ℝ) else 0, Finset.sum_eq_single_of_mem _ (hmem p₀.1).2]
      · simp
      · intro a _ ha
        simp [ha]
    have h2 := hq _ (hmem p₀.1).2 z (hk p₀)
    rw [← h1] at h2
    exact_mod_cast h2)
  refine ⟨⟨m, t, fun j => c (u j), fun j k => φ ⟨j, k⟩, fun j => hS _ (hmem j).1, fun p p' h => hφ h⟩,
    ⟨fun j => ?_, fun j k => ?_⟩,
    hsum fun i _ => len i, fun i f => ?_⟩
  · exact (hI _ (hmem j).2).1 (hI _ (hmem j).2).2.1
  · obtain ⟨q', h1, h2⟩ := hφT ⟨j, k⟩
    refine ⟨q', h2, (hI _ (hmem j).2).1 h1.1, ?_⟩
    rw [Prod.dist_eq]
    exact max_le ((hI _ (hmem j).2).2.2 _ h1.1) (hO _ (hk ⟨j, k⟩) _ h1.2)
  · unfold Strings.sum
    rw [Finset.sum_filter, hsum fun i' a => if i' = i then f (c a) else 0]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single_of_mem i hi fun i' _ h => by rw [ite_eq_right h, mul_zero], ite_eq_left rfl]
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i' hi' => ?_
      rw [ite_eq_right (fun h : i' = i => hi (h ▸ hi')), mul_zero]

end Place

/-! ### The deterministic core -/

section Core
variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam] {len : ι → ℕ}
  {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X}

theorem mass_univ (hD : Dn lam len ρ) :
    HasSum (fun i => (len i : ℝ) * ∫ x, ρ i x ∂lam) ((strP lam len hgt ρ).real univ) := by
  have h1 := strP_rect (hgt := hgt) hD MeasurableSet.univ MeasurableSet.univ
  simpa only [univ_prod_univ, mult_univ, setIntegral_univ] using h1

/-- The mass of the strings over G. -/
theorem mass_G (hD : Dn lam len ρ) (hG0 : lam (frontier G) = 0) :
    HasSum (fun i => (len i : ℝ) * ∫ x in G, ρ i x ∂lam)
      ((strP lam len hgt ρ).real univ - (strP lam len hgt ρ).real ((closure G)ᶜ ×ˢ univ)) := by
  have hc : MeasurableSet (closure G) := isClosed_closure.measurableSet
  have h2 := strP_rect (hgt := hgt) hD hc.compl MeasurableSet.univ
  have h3 : closure G =ᵐ[lam] G := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_) hG0, measure_mono_null (fun x hx => ?_) measure_empty⟩
    · rw [← closure_sdiff_interior]
      exact ⟨hx.1, fun h => hx.2 (interior_subset h)⟩
    · exact (hx.2 (subset_closure hx.1)).elim
  have e : (fun i => (len i : ℝ) * ∫ x in G, ρ i x ∂lam) =
      fun i => (len i : ℝ) * ∫ x, ρ i x ∂lam - (mult len hgt i univ : ℝ) * ∫ x in (closure G)ᶜ, ρ i x ∂lam := by
    funext i
    rw [mult_univ, ← mul_sub]
    rcases Nat.eq_zero_or_pos (len i) with e | e
    · rw [e]; simp
    · rw [← integral_add_compl hc (hD.int i e), setIntegral_congr_set h3]; ring
  rw [e]
  exact (mass_univ hD).sub h2

theorem int_le_mass (hD : Dn lam len ρ) {i : ι} (hi : 1 ≤ len i) (A : Set X) :
    ∫ x in A, ρ i x ∂lam ≤ (strP lam len hgt ρ).real univ := by
  have h1 := setInt_bounds hD A hi
  have h2 := setInt_bounds hD univ hi
  rw [setIntegral_univ] at h2
  refine h1.2.trans (le_trans ?_ (le_hasSum (mass_univ (hgt := hgt) hD) i fun j _ => ?_))
  · exact le_mul_of_one_le_left h2.1 (by exact_mod_cast hi)
  · rcases Nat.eq_zero_or_pos (len j) with e | e
    · rw [e]; simp
    · have h3 := (setInt_bounds hD univ e).1
      rw [setIntegral_univ] at h3
      exact mul_nonneg (Nat.cast_nonneg _) h3

/-- Finitely many types carry all but δ of the mass over G. -/
theorem types (hD : Dn lam len ρ) (hG0 : lam (frontier G) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset ι, (∀ i ∈ S, 1 ≤ len i) ∧ (strP lam len hgt ρ).real univ - (strP lam len hgt ρ).real ((closure G)ᶜ ×ˢ univ) - δ ≤
        ∑ i ∈ S, (len i : ℝ) * ∫ x in G, ρ i x ∂lam ∧ ∀ i, 1 ≤ len i → i ∉ S → ∫ x in G, ρ i x ∂lam ≤ δ := by
  classical
  have h1 := mass_G (hgt := hgt) hD hG0
  have h0 : ∀ i, 0 ≤ (len i : ℝ) * ∫ x in G, ρ i x ∂lam := fun i => by
    rcases Nat.eq_zero_or_pos (len i) with e | e
    · rw [e]; simp
    · exact mul_nonneg (Nat.cast_nonneg _) (setInt_bounds hD G e).1
  obtain ⟨S₀, hS₀⟩ := (h1.eventually (lt_mem_nhds (sub_lt_self _ hδ))).exists
  refine ⟨{i ∈ S₀ | 1 ≤ len i}, fun i hi => (Finset.mem_filter.1 hi).2, ?_, fun i hi hn => ?_⟩
  · rw [Finset.sum_filter_of_ne fun i _ h => ?_]
    · exact hS₀.le
    · by_contra h2
      exact h (by rw [show len i = 0 by omega]; simp)
  · have h2 : i ∉ S₀ := fun h => hn (Finset.mem_filter.2 ⟨h, hi⟩)
    have h3 := sum_le_hasSum (insert i S₀) (fun j _ => h0 j) h1
    rw [Finset.sum_insert h2] at h3
    have h4 : ∫ x in G, ρ i x ∂lam ≤ (len i : ℝ) * ∫ x in G, ρ i x ∂lam :=
      le_mul_of_one_le_left (setInt_bounds hD G hi).1 (by exact_mod_cast hi)
    linarith

/-- **Counting argument for Theorem A(ii).**  For every ε > 0 there are finitely many open sets U and numbers δ > 0, N₀ such that
the following holds for all N ≥ N₀.  If a configuration of n roots satisfies #(U)/N ≥ μ(U) - δ for these sets, μ the measure of
the strings, and n/N ≤ μ(X × Z) + δ, then there are disjoint strings with the properties of Theorem A(ii) up to the error ε. -/
theorem core (hD : Dn lam len ρ) (hG : IsOpen G) (hG0 : lam (frontier G) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (𝒰 : Finset (Set (X × Z))) (N₀ : ℕ), 0 < δ ∧ (∀ U ∈ 𝒰, IsOpen U) ∧
      ∀ (N n : ℕ) (w : Fin n → Option (X × Z)), N₀ ≤ N →
        (∀ U ∈ 𝒰, (strP lam len hgt ρ).real U - δ ≤ (hits w U : ℝ) / N) →
        (n : ℝ) / N ≤ (strP lam len hgt ρ).real univ + δ → ∃ S, Fits lam len hgt ρ G N w ε S := by
  classical
  set μ := strP lam len hgt ρ with hμ
  set ν := μ.real univ with hν
  set E : Set (X × Z) := (closure G)ᶜ ×ˢ univ with hE
  have hν0 : 0 ≤ ν := measureReal_nonneg
  -- the types
  obtain ⟨S, hS, hS1, hS2⟩ := types (hgt := hgt) hD hG0 (show 0 < ε/8 by positivity)
  rw [← hμ, ← hν, ← hE] at hS1
  set K : ℝ := ∑ i ∈ S, (len i : ℝ) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  -- the pieces
  set δ₁ := ε / (8 * (K + 1) * (ν + 1)) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hd1 : δ₁ * (K + 1) ≤ ε/8 := by
    rw [hδ₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg hε.le (by positivity : 0 ≤ K + 1)) hν0]
  have hd2 : δ₁ * (ν + 1) ≤ ε/8 := by
    rw [hδ₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg hε.le (by positivity : 0 ≤ ν + 1)) hK0]
  obtain ⟨A, I, c, hI, hd, hloss⟩ := pieces lam hG S (fun i hi => (hD.int i (hS i hi)).integrableOn) hδ₁0
  -- the heights
  let H : Finset Z := S.biUnion fun i => (Finset.Icc 1 (len i)).image (hgt i)
  have hH : ∀ i ∈ S, ∀ k ∈ Finset.Icc 1 (len i), hgt i k ∈ (H : Set Z) := fun i hi k hk =>
    Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem _ hk⟩)
  obtain ⟨V, hV, hVd⟩ := H.finite_toSet.t2_separation
  let O : Z → Set Z := fun z => V z ∩ Metric.ball z ε
  have hOo : ∀ z, IsOpen (O z) := fun z => (hV z).2.inter Metric.isOpen_ball
  -- the margin
  set C : ℝ := A.card * K with hC
  have hC0 : 0 ≤ C := by positivity
  set δ := ε / (8 * (C + A.card + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hd3 : δ * (C + A.card + 1) = ε/8 := by rw [hδ]; field_simp
  refine ⟨δ, insert E ((A ×ˢ H).image fun p => I p.1 ×ˢ O p.2), ⌈1/δ⌉₊, hδ0, fun U hU => ?_, fun N n w hN hU hn => ?_⟩
  · rcases Finset.mem_insert.1 hU with rfl | hU
    · exact isClosed_closure.isOpen_compl.prod isOpen_univ
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hU
      exact (hI _ (Finset.mem_product.1 hp).1).1.prod (hOo _)
  have hN1 : 1/δ ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.2 hN)
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  -- the requests
  set J : ι → ℕ → ℝ := fun i a => ∫ x in I a, ρ i x ∂lam with hJ
  have hJ0 : ∀ i ∈ S, ∀ a, 0 ≤ J i a := fun i hi a => (setInt_bounds hD (I a) (hS i hi)).1
  let q : ι → ℕ → ℕ := fun i a => ⌊(N:ℝ) * (J i a - δ)⌋₊
  have hq : ∀ i ∈ S, ∀ a, J i a - 2 * δ ≤ (q i a : ℝ) / N ∧ (q i a : ℝ) / N ≤ J i a := fun i hi a =>
    floor_err (hJ0 i hi a) hδ0 hN1
  have hδ₁ε : δ₁ ≤ ε := by
    have : δ₁ * 1 ≤ δ₁ * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ₁0.le
    linarith
  obtain ⟨s, h1, h2, h3⟩ := place (w := w) hS
    (fun a ha => ⟨(hI a ha).2.1, (hI a ha).2.2.1, fun x hx => ((hI a ha).2.2.2 x hx).trans hδ₁ε⟩)
    hd hH (O := O) (fun z _ y hy => (Metric.mem_ball.1 hy.2).le)
    (fun z hz z' hz' h => (hVd hz hz' h).mono inter_subset_left inter_subset_left) q fun a ha z hz => by
      refine demand S (fun i hi => hJ0 i hi a) (fun i => mult len hgt i {z}) N hδ0 ?_
      have h4 := hU (I a ×ˢ O z) (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(a, z), Finset.mem_product.2 ⟨ha, hz⟩, rfl⟩))
      rw [le_div_iff₀ hN0, mul_comm] at h4
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ δ) hN0.le) h4
      refine le_trans (Finset.sum_le_sum fun i hi => ?_)
        (sum_le_hasSum S (fun i _ => mult_nonneg hD _ _ i)
          (strP_rect (hgt := hgt) hD (hI a ha).1.measurableSet (hOo z).measurableSet))
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mult_mono i ?_)) (hJ0 i hi a)
      exact singleton_subset_iff.2 ⟨(hV z).1, Metric.mem_ball_self hε⟩
  have hloss' : ∀ i ∈ S, ∫ x in G, ρ i x ∂lam - ∑ a ∈ A, J i a ≤ δ₁ := fun i hi => (le_abs_self _).trans (hloss i hi)
  refine ⟨s, h1, ?_, fun i hi f hf hf1 => ?_⟩
  · -- the remaining roots
    have h4 := Strings.count h1
    have h5 := hU E (Finset.mem_insert_self _ _)
    rw [le_div_iff₀ hN0] at h5
    rw [div_le_iff₀ hN0] at hn
    have h6 : ((s.rest G w).ncard : ℝ) + ∑ j, (len (s.t j) : ℝ) + hits w E = n := by exact_mod_cast h4
    rw [h2] at h6
    have h7 : N * (∑ i ∈ S, (len i : ℝ) * ∫ x in G, ρ i x ∂lam - K * δ₁ - 2 * δ * C) ≤ ∑ a ∈ A, ∑ i ∈ S, (q i a : ℝ) * len i := by
      rw [Finset.sum_comm]
      have h8 : ∀ i ∈ S, N * ((len i : ℝ) * ∫ x in G, ρ i x ∂lam - len i * δ₁ - 2 * δ * (A.card * len i)) ≤
          ∑ a ∈ A, (q i a : ℝ) * len i := by
        intro i hi
        have h9 : ∑ a ∈ A, (J i a - 2 * δ) ≤ ∑ a ∈ A, (q i a : ℝ) / N := Finset.sum_le_sum fun a _ => (hq i hi a).1
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, le_div_iff₀ hN0] at h9
        rw [← Finset.sum_mul]
        have h10 := hloss' i hi
        have h11 : (0:ℝ) ≤ len i := Nat.cast_nonneg _
        have h12 : (∫ x in G, ρ i x ∂lam - δ₁ - A.card * (2 * δ)) * N ≤ ∑ a ∈ A, (q i a : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right (by linarith) hN0.le) h9
        calc _ = ((∫ x in G, ρ i x ∂lam - δ₁ - A.card * (2 * δ)) * N) * len i := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h12 h11
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h8)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have h8 : δ₁ * K ≤ ε/8 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hδ₁0.le) hd1
    have h9 : δ * (C + 1) ≤ ε/8 := by
      rw [← hd3]
      exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) A.card]) hδ0.le
    have h10 : ((s.rest G w).ncard : ℝ) ≤ N * (ε/8 + K * δ₁ + 2 * δ * C + 2 * δ) := by nlinarith
    refine h10.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hN0.le
  · rw [h3]
    by_cases hiS : i ∈ S
    · rw [ite_eq_left hiS, Finset.sum_div]
      have h4 := cen_err (lam := lam) hδ₁0.le hI hd (hD.int i hi) (hD.nonneg i hi) (y := fun a => (q i a : ℝ) / N) (η := 2 * δ)
        (fun a _ => by rw [abs_le]; constructor <;> linarith [(hq i hiS a).1, (hq i hiS a).2]) hf hf1
      have h5 : ∑ a ∈ A, (q i a : ℝ) * f (c a) / N = ∑ a ∈ A, (q i a : ℝ) / N * f (c a) := Finset.sum_congr rfl fun a _ => by ring
      rw [h5]
      refine h4.trans ?_
      have h6 := int_le_mass (hgt := hgt) hD hi G
      have h7 := hloss' i hiS
      have h8 : δ₁ * ∫ x in G, ρ i x ∂lam ≤ δ₁ * (ν + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ₁0.le
      have h9 : δ * A.card ≤ ε/8 := by
        rw [← hd3]
        exact mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      have h10 : δ₁ ≤ δ₁ * (ν + 1) := le_mul_of_one_le_right hδ₁0.le (by linarith)
      linarith
    · rw [ite_eq_right hiS, zero_div, zero_sub, abs_neg]
      refine (abs_int_le (hD.int i hi).integrableOn (ae_restrict_of_ae ((hD.nonneg i hi).mono fun x hx => ?_))).trans
        ((hS2 i hi hiS).trans (by linarith))
      rw [abs_mul, abs_of_nonneg hx]
      exact mul_le_of_le_one_left hx (hf1 x)

end Core

#print axioms floor_err
#print axioms cen_err
#print axioms place
#print axioms types
#print axioms core

end XXZ.AnnalsGibbs.TBA.Asg
end
