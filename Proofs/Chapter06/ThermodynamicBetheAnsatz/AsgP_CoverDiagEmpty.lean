import AnnalsGibbs.ClaudeTBAAsgK

/-!
Theorem A(ii), "Assignment of individual roots" (13_matching.tex, end): the statement in probability.

If the normalized counting measures of the roots satisfy the open-set lower bounds and the convergence of the total number in
probability, then strings with a deviation tending to zero can be chosen for each sample; they contain all but o(L) of the
physical roots, and the centre measures of every type converge weakly, in probability.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Asg
open Raw

/-! ### From Lipschitz functions to bounded continuous functions -/

section Lip
variable {X : Type*} [PseudoMetricSpace X] [Nonempty X]

/-- A bounded continuous function is the increasing limit of the Lipschitz functions inf_y (f(y) + k dist(x,y)). -/
theorem lip_approx {f : X → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∃ g : ℕ → X → ℝ, (∀ k x, -C ≤ g k x ∧ g k x ≤ f x) ∧ (∀ (k : ℕ) x y, g k x ≤ g k y + k * dist x y) ∧
      ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (f x)) := by
  have hb : ∀ (k : ℕ) x, BddBelow (range fun y => f y + k * dist x y) := fun k x => by
    refine ⟨-C, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := (abs_le.1 (hC y)).1
    have h2 : (0:ℝ) ≤ k * dist x y := by positivity
    change -C ≤ f y + k * dist x y
    linarith
  have h1 : ∀ (k : ℕ) x, ⨅ y, (f y + k * dist x y) ≤ f x := fun k x => by
    refine (ciInf_le (hb k x) x).trans (le_of_eq ?_)
    rw [dist_self]; ring
  refine ⟨fun k x => ⨅ y, (f y + k * dist x y), fun k x => ⟨le_ciInf fun y => ?_, h1 k x⟩, fun k x y => ?_, fun x => ?_⟩
  · have := (abs_le.1 (hC y)).1
    have h2 : (0:ℝ) ≤ k * dist x y := by positivity
    linarith
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun z => ?_
    have h2 := ciInf_le (hb k x) z
    have h3 : (k:ℝ) * dist x z ≤ k * dist x y + k * dist y z := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (Nat.cast_nonneg k)
    linarith
  · rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨r, hr, h2⟩ := (Metric.continuousAt_iff.1 (hf.continuousAt (x := x))) (η/2) (half_pos hη)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*C/r)] with k hk
    have h3 : f x - η/2 ≤ ⨅ y, (f y + k * dist x y) := le_ciInf fun y => by
      by_cases h4 : dist y x < r
      · have h5 := h2 h4
        rw [Real.dist_eq] at h5
        have h6 : (0:ℝ) ≤ k * dist x y := by positivity
        linarith [(abs_lt.1 h5).1]
      · rw [not_lt, dist_comm] at h4
        have h5 : 2*C ≤ k * r := (div_le_iff₀ hr).1 hk
        have h6 : (k:ℝ) * r ≤ k * dist x y := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg k)
        linarith [(abs_le.1 (hC y)).1, (abs_le.1 (hC x)).2]
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [h1 k x]

variable [MeasurableSpace X] [BorelSpace X]

/-- A small bounded Lipschitz distance to a fixed finite measure gives a lower bound for the integral of a bounded continuous
function.  M is the integration against the other measure. -/
theorem bl_lower (m : Measure X) [IsFiniteMeasure m] {f : X → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {η : ℝ}
    (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ∀ M : (X → ℝ) → ℝ, (∀ g h, (∀ x, g x ≤ h x) → M g ≤ M h) →
      (∀ (a : ℝ) g, M (fun x => a * g x) = a * M g) →
      (∀ g : X → ℝ, LipschitzWith 1 g → (∀ x, |g x| ≤ 1) → |M g - ∫ x, g x ∂m| ≤ ε) → ∫ x, f x ∂m - η ≤ M f := by
  obtain ⟨g, h1, h2, h3⟩ := lip_approx hf hC
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary X))
  have hl : ∀ (k : ℕ) x y, |g k x - g k y| ≤ k * dist x y := fun k x y => by
    rw [abs_sub_le_iff]
    constructor
    · linarith [h2 k x y]
    · have := h2 k y x; rw [dist_comm] at this; linarith
  have hL : ∀ (k : ℕ), LipschitzWith k (g k) := fun k => LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]; exact hl k x y
  have h4 : Tendsto (fun k => ∫ x, g k x ∂m) atTop (𝓝 (∫ x, f x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => (hL k).continuous.aestronglyMeasurable)
      (integrable_const C)
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ h3)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(h1 k x).1, (h1 k x).2.trans (abs_le.1 (hC x)).2⟩
  obtain ⟨k, hk⟩ := (h4.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hη)))).exists
  set B : ℝ := C + k + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨η / (2*B), by positivity, fun M hM hs hd => ?_⟩
  have h5 := hd (fun x => B⁻¹ * g k x) (LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hB0), NNReal.coe_one, one_mul, inv_mul_le_iff₀ hB0]
      exact (hl k x y).trans (mul_le_mul_of_nonneg_right (by rw [hB]; linarith) dist_nonneg)) (fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hB0), inv_mul_le_iff₀ hB0, mul_one, abs_le]
      have h6 := h1 k x
      have h7 := (abs_le.1 (hC x)).2
      have h8 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      constructor <;> linarith)
  rw [hs, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hB0), inv_mul_le_iff₀ hB0] at h5
  have h6 : B * (η / (2*B)) = η/2 := by field_simp
  rw [h6] at h5
  have h7 := (abs_le.1 h5).1
  have h8 := hM _ _ fun x => (h1 k x).2
  linarith

/-- The same for both sides. -/
theorem bl_bound (m : Measure X) [IsFiniteMeasure m] (f : X →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : (X → ℝ) → ℝ, (∀ g h, (∀ x, g x ≤ h x) → M g ≤ M h) → (∀ (a : ℝ) g, M (fun x => a * g x) = a * M g) →
      (∀ g : X → ℝ, LipschitzWith 1 g → (∀ x, |g x| ≤ 1) → |M g - ∫ x, g x ∂m| ≤ ε) → |M f - ∫ x, f x ∂m| ≤ η := by
  have hC : ∀ x, |f x| ≤ ‖f‖ := fun x => f.norm_coe_le_norm x
  obtain ⟨ε₁, h1, h2⟩ := bl_lower m f.continuous hC hη
  obtain ⟨ε₂, h3, h4⟩ := bl_lower m (f := fun x => (-1) * f x) (f.continuous.const_smul (-1:ℝ)) (C := ‖f‖) (fun x => by
    rw [abs_mul, abs_neg, abs_one, one_mul]; exact hC x) hη
  refine ⟨min ε₁ ε₂, lt_min h1 h3, fun M hM hs hd => ?_⟩
  have h5 := h2 M hM hs fun g hg hg1 => (hd g hg hg1).trans (min_le_left _ _)
  have h6 := h4 M hM hs fun g hg hg1 => (hd g hg hg1).trans (min_le_right _ _)
  rw [hs, integral_const_mul] at h6
  rw [abs_le]
  constructor <;> linarith

end Lip

/-! ### The statement for one configuration with given test functions -/

section Cover
variable {X Z ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] [MeasurableSpace X]

/-- An assignment with the error ε for a set F of pairs (type, bounded continuous function): disjoint strings over G whose members
are at a distance ≤ ε from their ideal positions, which contain all but at most εN roots (lifts in the open reflected half are not
counted), and whose centre measures satisfy |N⁻¹ Σ_{s of type i} f(c_s) - ∫_G f ρ_i dλ| ≤ ε for (i,f) ∈ F. -/
def Cover (lam : Measure X) (len : ι → ℕ) (hgt : ι → ℕ → Z) (ρ : ι → X → ℝ) (G : Set X) (ε : ℝ) (F : Set (ι × (X →ᵇ ℝ))) (N : ℕ)
    {n : ℕ} (w : Fin n → Option (X × Z)) : Prop :=
  ∃ S : Strings len X n, S.Near hgt G w ε ∧ ((S.rest G w).ncard : ℝ) ≤ ε * N ∧
    ∀ p ∈ F, 1 ≤ len p.1 → |S.sum p.1 p.2 / N - ∫ x in G, p.2 x * ρ p.1 x ∂lam| ≤ ε

/-- In particular, all but at most εN of the roots over G are members of the strings. -/
theorem Cover.count_G {lam : Measure X} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X} {ε : ℝ}
    {F : Set (ι × (X →ᵇ ℝ))} {N n : ℕ} {w : Fin n → Option (X × Z)} (h : Cover lam len hgt ρ G ε F N w) :
    ∃ S : Strings len X n, S.Near hgt G w ε ∧
      ({i | (∃ q, w i = some q ∧ q.1 ∈ G) ∧ ∀ s k, S.a s k ≠ i}.ncard : ℝ) ≤ ε * N := by
  obtain ⟨S, h1, h2, _⟩ := h
  have h3 : {i | (∃ q, w i = some q ∧ q.1 ∈ G) ∧ ∀ s k, S.a s k ≠ i} ⊆ S.rest G w := by
    rintro i ⟨⟨q', h3, h4⟩, h5⟩
    refine ⟨h5, fun q hq => ?_⟩
    rw [h3, Option.some_inj] at hq
    exact hq ▸ subset_closure h4
  exact ⟨S, h1, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard h3 (Set.toFinite _))) h2⟩

variable [Nonempty X] [BorelSpace X] {lam : Measure X} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X}

/-- For a bounded continuous function f the centre measures of type i are close to ρ_i dλ if `Fits` holds with a small error. -/
theorem cen_all (hD : Dn lam len ρ) {i : ι} (hi : 1 ≤ len i) (f : X →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (N n : ℕ) (w : Fin n → Option (X × Z)) (S : Strings len X n) (ε' : ℝ), ε' ≤ ε →
      Fits lam len hgt ρ G N w ε' S → |S.sum i f / N - ∫ x in G, f x * ρ i x ∂lam| ≤ η := by
  classical
  have h0 : AEMeasurable (fun x => ENNReal.ofReal (ρ i x)) (lam.restrict G) :=
    (hD.int i hi).integrableOn.aemeasurable.ennreal_ofReal
  let m : Measure X := (lam.restrict G).withDensity fun x => ENNReal.ofReal (ρ i x)
  have : IsFiniteMeasure m := isFiniteMeasure_withDensity_ofReal (hD.int i hi).integrableOn.2
  have h1 : ∀ g : X → ℝ, ∫ x, g x ∂m = ∫ x in G, g x * ρ i x ∂lam := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul₀ h0 (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hD.nonneg i hi)] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  obtain ⟨ε, hε, h2⟩ := bl_bound m f hη
  refine ⟨ε, hε, fun N n w S ε' hε' hS => ?_⟩
  have h3 := h2 (fun g => S.sum i g / N) (fun g h hgh => ?_) (fun a g => ?_) fun g hg hg1 => by
    rw [h1]; exact (hS.cen i hi g hg hg1).trans hε'
  · rwa [h1] at h3
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => hgh _) (Nat.cast_nonneg N)
  · change (∑ s with S.t s = i, a * g (S.c s)) / _ = a * ((∑ s with S.t s = i, g (S.c s)) / _)
    rw [← Finset.mul_sum, mul_div_assoc]

/-- For finitely many test functions the bounded Lipschitz condition gives an assignment with the error ε. -/
theorem cover_of_fits (hD : Dn lam len ρ) {F : Set (ι × (X →ᵇ ℝ))} (hF : F.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ (N n : ℕ) (w : Fin n → Option (X × Z)), (∃ S, Fits lam len hgt ρ G N w ε' S) →
      Cover lam len hgt ρ G ε F N w := by
  have h1 : ∀ p : ι × (X →ᵇ ℝ), ∃ δ : ℝ, 0 < δ ∧ (1 ≤ len p.1 →
      ∀ (N n : ℕ) (w : Fin n → Option (X × Z)) (S : Strings len X n) (ε' : ℝ), ε' ≤ δ →
        Fits lam len hgt ρ G N w ε' S → |S.sum p.1 p.2 / N - ∫ x in G, p.2 x * ρ p.1 x ∂lam| ≤ ε) := fun p => by
    by_cases hp : 1 ≤ len p.1
    · obtain ⟨δ, h1, h2⟩ := cen_all (Z := Z) (hgt := hgt) (G := G) hD hp p.2 hε
      exact ⟨δ, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h => (hp h).elim⟩
  choose δ hδ h2 using h1
  obtain ⟨ε₁, h3, h4⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ p ∈ F, ε₁ ≤ δ p := by
    induction F, hF using Set.Finite.induction_on with
    | empty => exact ⟨1, one_pos, fun p hp => hp.elim⟩
    | @insert p₀ _ _ _ ih =>
      obtain ⟨ε₁, h3, h4⟩ := ih
      refine ⟨min ε₁ (δ p₀), lt_min h3 (hδ p₀), fun p hp => ?_⟩
      rcases hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h4 p hp)
  refine ⟨min ε ε₁, lt_min hε h3, fun N n w ⟨S, hS⟩ => ⟨S, hS.near.mono (min_le_left _ _), hS.rest.trans ?_, fun p hp h5 => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)
  · exact h2 p h5 N n w S _ ((min_le_right _ _).trans (h4 p hp)) hS

end Cover

/-! ### The statement in probability -/

/-- A diagonal choice: if u k L → 0 as L → ∞ for every k, there are k_L → ∞ with u k_L L → 0. -/
theorem diagonal {u : ℕ → ℕ → ℝ≥0∞} (h : ∀ k, Tendsto (u k) atTop (𝓝 0)) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ Tendsto (fun L => u (κ L) L) atTop (𝓝 0) := by
  classical
  have h1 : ∀ k : ℕ, ∃ M, ∀ L, M ≤ L → u k L ≤ ((k:ℝ≥0∞) + 1)⁻¹ := fun k => by
    have h2 : ∀ᶠ L in atTop, u k L ≤ ((k:ℝ≥0∞) + 1)⁻¹ :=
      (h k).eventually (Iic_mem_nhds (ENNReal.inv_pos.2 (by finiteness)))
    exact eventually_atTop.1 h2
  choose M hM using h1
  let κ : ℕ → ℕ := fun L => Nat.findGreatest (fun k => M k ≤ L) L
  have h2 : Tendsto κ atTop atTop := tendsto_atTop.2 fun K => by
    filter_upwards [eventually_ge_atTop (max K (M K))] with L hL
    exact Nat.le_findGreatest ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hL)
  refine ⟨κ, h2, ?_⟩
  have h3 : Tendsto (fun L => ((κ L:ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k : ℕ => ((k:ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      exact this.congr fun k => by push_cast; rfl
    exact h4.comp h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun L => zero_le) ?_
  filter_upwards [eventually_ge_atTop (M 0)] with L hL
  exact hM _ _ (Nat.findGreatest_spec (P := fun k => M k ≤ L) (Nat.zero_le L) hL)

section Prob
variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam] {len : ι → ℕ}
  {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {N : ℕ → ℕ} {n : ∀ L, Ω L → ℕ}
  {w : ∀ L ω, Fin (n L ω) → Option (X × Z)}

/-- The counting argument with test functions: for every ε > 0 and every finite set F of pairs (type, test function) there are
finitely many open sets such that the lower bounds for these sets and the upper bound for the number of roots imply `Cover`. -/
theorem core_cover (hD : Dn lam len ρ) (hG : IsOpen G) (hG0 : lam (frontier G) = 0) {ε : ℝ} (hε : 0 < ε)
    {F : Set (ι × (X →ᵇ ℝ))} (hF : F.Finite) :
    ∃ (δ : ℝ) (𝒰 : Finset (Set (X × Z))) (N₀ : ℕ), 0 < δ ∧ (∀ U ∈ 𝒰, IsOpen U) ∧
      ∀ (N n : ℕ) (w : Fin n → Option (X × Z)), N₀ ≤ N →
        (∀ U ∈ 𝒰, (strP lam len hgt ρ).real U - δ ≤ (hits w U : ℝ) / N) →
        (n : ℝ) / N ≤ (strP lam len hgt ρ).real univ + δ → Cover lam len hgt ρ G ε F N w := by
  obtain ⟨ε', h1, h2⟩ := cover_of_fits (Z := Z) (hgt := hgt) (G := G) hD hF hε
  obtain ⟨δ, 𝒰, N₀, h3, h4, h5⟩ := core (hgt := hgt) hD hG hG0 h1
  exact ⟨δ, 𝒰, N₀, h3, h4, fun N n w hN hU hn => h2 N n w (h5 N n w hN hU hn)⟩

/-- The hypothesis on the roots.  In probability, N_L⁻¹ #{i : w_i ∈ U} ≥ μ(U) - ε for every open set U and every ε > 0, and the
number of roots divided by N_L tends to μ(X × Z). -/
structure RootsTo (P : ∀ L, Measure (Ω L)) (N : ℕ → ℕ) (w : ∀ L ω, Fin (n L ω) → Option (X × Z)) (μ : Measure (X × Z)) :
    Prop where
  lower : ∀ U : Set (X × Z), IsOpen U → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L => P L {ω | (hits (w L ω) U : ℝ) / N L < μ.real U - ε}) atTop (𝓝 0)
  total : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / N L - μ.real univ|}) atTop (𝓝 0)

/-- With probability tending to one there are strings with the properties of Theorem A(ii) up to a given error ε > 0. -/
theorem fits_prob (hN : Tendsto N atTop atTop) (h : RootsTo P N w (strP lam len hgt ρ)) (hD : Dn lam len ρ) (hG : IsOpen G)
    (hG0 : lam (frontier G) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ¬ ∃ S, Fits lam len hgt ρ G (N L) (w L ω) ε S}) atTop (𝓝 0) := by
  obtain ⟨δ, 𝒰, N₀, hδ, hU, hc⟩ := core (hgt := hgt) hD hG hG0 hε
  have h1 : Tendsto (fun L => ∑ U ∈ 𝒰, P L {ω | (hits (w L ω) U : ℝ) / N L < (strP lam len hgt ρ).real U - δ} +
      P L {ω | δ ≤ |(n L ω : ℝ) / N L - (strP lam len hgt ρ).real univ|}) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum 𝒰 fun U hU' => h.lower U (hU U hU') δ hδ
    simpa using h2.add (h.total δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun L => zero_le) ?_
  filter_upwards [hN.eventually_ge_atTop N₀] with L hL
  refine (measure_mono fun ω hω => ?_).trans
    ((measure_union_le (⋃ U ∈ 𝒰, {ω | (hits (w L ω) U : ℝ) / N L < (strP lam len hgt ρ).real U - δ}) _).trans
      (add_le_add_left (measure_biUnion_finset_le _ _) _))
  by_contra hn
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, not_le, exists_prop, not_and] at hn
  exact hω (hc (N L) (n L ω) (w L ω) hL hn.1 (by linarith [(abs_lt.1 hn.2).2]))

/-- **The probability form.**  For every ε > 0 and every finite set F of pairs (type, test function), P_L{¬ Cover ε F} → 0. -/
theorem cover_prob (hN : Tendsto N atTop atTop) (h : RootsTo P N w (strP lam len hgt ρ)) (hD : Dn lam len ρ) (hG : IsOpen G)
    (hG0 : lam (frontier G) = 0) {ε : ℝ} (hε : 0 < ε) {F : Set (ι × (X →ᵇ ℝ))} (hF : F.Finite) :
    Tendsto (fun L => P L {ω | ¬ Cover lam len hgt ρ G ε F (N L) (w L ω)}) atTop (𝓝 0) := by
  obtain ⟨ε', h1, h2⟩ := cover_of_fits (Z := Z) (hgt := hgt) (G := G) hD hF hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (fits_prob hN h hD hG hG0 h1) (fun L => zero_le)
    fun L => measure_mono fun ω hω h3 => hω (h2 _ _ _ h3)

/-- **The diagonal form.**  For a sequence p_0, p_1, … of pairs (type, test function) there are ε_L → 0 and k_L → ∞ such that
P_L{¬ Cover ε_L {p_0, …, p_{k_L - 1}}} → 0. -/
theorem cover_diag (hN : Tendsto N atTop atTop) (h : RootsTo P N w (strP lam len hgt ρ)) (hD : Dn lam len ρ) (hG : IsOpen G)
    (hG0 : lam (frontier G) = 0) (p : ℕ → ι × (X →ᵇ ℝ)) :
    ∃ (ε : ℕ → ℝ) (κ : ℕ → ℕ), (∀ L, 0 < ε L) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto κ atTop atTop ∧
      Tendsto (fun L => P L {ω | ¬ Cover lam len hgt ρ G (ε L) (p '' Iio (κ L)) (N L) (w L ω)}) atTop (𝓝 0) := by
  obtain ⟨κ, h1, h2⟩ := diagonal fun k : ℕ =>
    cover_prob hN h hD hG hG0 (ε := 1/((k:ℝ)+1)) (by positivity) ((finite_Iio k).image p)
  exact ⟨fun L => 1/((κ L:ℝ)+1), κ, fun L => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp h1, h1, h2⟩

/-- The diagonal form without test functions. -/
theorem cover_diag_empty (hN : Tendsto N atTop atTop) (h : RootsTo P N w (strP lam len hgt ρ)) (hD : Dn lam len ρ) (hG : IsOpen G)
    (hG0 : lam (frontier G) = 0) : ∃ ε : ℕ → ℝ, (∀ L, 0 < ε L) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun L => P L {ω | ¬ Cover lam len hgt ρ G (ε L) ∅ (N L) (w L ω)}) atTop (𝓝 0) := by
  obtain ⟨κ, h1, h2⟩ := diagonal fun k : ℕ => cover_prob hN h hD hG hG0 (ε := 1/((k:ℝ)+1)) (by positivity) finite_empty
  exact ⟨fun L => 1/((κ L:ℝ)+1), fun L => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp h1, h2⟩

/-! ### Strings chosen for each sample -/

/-- No strings. -/
def noStrings (len : ι → ℕ) (X : Type*) (n : ℕ) : Strings len X n :=
  ⟨0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun p => p.1.elim0⟩

/-- **The conclusion of Theorem A(ii).**  For each length L and each sample ω, S_L(ω) are disjoint strings formed by the roots
w_L(ω) over G; r = 1 for periodic and r = 2 for open ends.  In probability, as L → ∞,
 (dev) the largest distance of a member of a string from its ideal position tends to zero,
 (rest) the number of roots outside the strings is o(L), where only the lifts in the open reflected half are not counted,
 (cen) for every type i the centre measure L⁻¹ Σ_s δ_{c_s} converges weakly to r ρ_i dλ on G. -/
structure CoveredBy (P : ∀ L, Measure (Ω L)) (r : ℕ) (lam : Measure X) (len : ι → ℕ) (hgt : ι → ℕ → Z) (ρ : ι → X → ℝ) (G : Set X)
    (w : ∀ L ω, Fin (n L ω) → Option (X × Z)) (S : ∀ L ω, Strings len X (n L ω)) : Prop where
  dev : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ (S L ω).Near hgt G (w L ω) ε}) atTop (𝓝 0)
  rest : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ (((S L ω).rest G (w L ω)).ncard : ℝ) / L}) atTop (𝓝 0)
  cen : ∀ i, 1 ≤ len i → ∀ (f : X →ᵇ ℝ) (ε : ℝ), 0 < ε →
    Tendsto (fun L => P L {ω | ε ≤ |(S L ω).sum i f / L - r * ∫ x in G, f x * ρ i x ∂lam|}) atTop (𝓝 0)

/-- **Theorem A(ii) from the convergence of the roots.**  If the roots, with the normalization rL, satisfy `RootsTo` for the
measure of the strings, then strings with the properties of Theorem A(ii) can be chosen for each length and each sample. -/
theorem exists_strings {r : ℕ} (hr : 0 < r) (h : RootsTo P (fun L => r * L) w (strP lam len hgt ρ)) (hD : Dn lam len ρ)
    (hG : IsOpen G) (hG0 : lam (frontier G) = 0) : ∃ S : ∀ L ω, Strings len X (n L ω), CoveredBy P r lam len hgt ρ G w S := by
  classical
  have hN : Tendsto (fun L : ℕ => r * L) atTop atTop := tendsto_id.const_mul_atTop' hr
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨κ, h1, h2⟩ := diagonal fun k : ℕ => fits_prob hN h hD hG hG0 (ε := 1/((k:ℝ)+1)) (by positivity)
  let e : ℕ → ℝ := fun L => 1/((κ L:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp h1
  let S : ∀ L ω, Strings len X (n L ω) := fun L ω =>
    if h : ∃ S, Fits lam len hgt ρ G (r * L) (w L ω) (e L) S then h.choose else noStrings len X _
  have hS : ∀ L ω, (∃ S, Fits lam len hgt ρ G (r * L) (w L ω) (e L) S) → Fits lam len hgt ρ G (r * L) (w L ω) (e L) (S L ω) :=
    fun L ω h => by
      change Fits lam len hgt ρ G (r * L) (w L ω) (e L) (if h : _ then _ else _)
      rw [dite_eq_left h]
      exact h.choose_spec
  -- an event contained in the bad event has small probability
  have hbad : ∀ A : ∀ L, Set (Ω L), (∀ᶠ L in atTop, ∀ ω ∈ A L, ¬ Fits lam len hgt ρ G (r * L) (w L ω) (e L) (S L ω)) →
      Tendsto (fun L => P L (A L)) atTop (𝓝 0) := fun A hA =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun L => zero_le)
      (hA.mono fun L hL => measure_mono fun ω hω h3 => hL ω hω (hS L ω h3))
  refine ⟨S, fun ε hε => hbad _ ?_, fun ε hε => hbad _ ?_, fun i hi f ε hε => hbad _ ?_⟩
  · filter_upwards [he.eventually (Iic_mem_nhds hε)] with L hL ω hω h3
    exact hω (h3.near.mono hL)
  · filter_upwards [he.eventually (gt_mem_nhds (show 0 < ε / r by positivity)), eventually_gt_atTop 0] with L hL hL0 ω hω h3
    have hL' : (0:ℝ) < L := by exact_mod_cast hL0
    have h4 := h3.rest
    rw [le_div_iff₀ hL'] at hω
    push_cast at h4
    rw [lt_div_iff₀ hr'] at hL
    nlinarith
  · obtain ⟨ε₁, h3, h4⟩ := cen_all (Z := Z) (hgt := hgt) (G := G) hD hi f (show 0 < ε / (2*r) by positivity)
    filter_upwards [he.eventually (Iic_mem_nhds h3), eventually_gt_atTop 0] with L hL hL0 ω hω h5
    have hL' : (0:ℝ) < L := by exact_mod_cast hL0
    have h6 := h4 _ _ _ _ _ hL h5
    have h7 : (S L ω).sum i f / L - r * ∫ x in G, f x * ρ i x ∂lam =
        r * ((S L ω).sum i f / ((r * L : ℕ) : ℝ) - ∫ x in G, f x * ρ i x ∂lam) := by
      push_cast; field_simp
    rw [h7, abs_mul, abs_of_pos hr'] at hω
    have h8 := mul_le_mul_of_nonneg_left h6 hr'.le
    have h9 : (r:ℝ) * (ε / (2*r)) = ε/2 := by field_simp
    linarith

/-- Theorem A(ii) in its three forms: strings chosen for each sample, the statement for every error ε and finitely many test
functions, and the statement with ε_L → 0 and the first k_L → ∞ members of a sequence of test functions. -/
structure Assigned (P : ∀ L, Measure (Ω L)) (r : ℕ) (lam : Measure X) (len : ι → ℕ) (hgt : ι → ℕ → Z) (ρ : ι → X → ℝ) (G : Set X)
    (w : ∀ L ω, Fin (n L ω) → Option (X × Z)) : Prop where
  strings : ∃ S : ∀ L ω, Strings len X (n L ω), CoveredBy P r lam len hgt ρ G w S
  cover : ∀ (ε : ℝ) (F : Set (ι × (X →ᵇ ℝ))), 0 < ε → F.Finite →
    Tendsto (fun L => P L {ω | ¬ Cover lam len hgt ρ G ε F (r * L) (w L ω)}) atTop (𝓝 0)
  diag : ∀ p : ℕ → ι × (X →ᵇ ℝ), ∃ (ε : ℕ → ℝ) (κ : ℕ → ℕ), (∀ L, 0 < ε L) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto κ atTop atTop ∧
    Tendsto (fun L => P L {ω | ¬ Cover lam len hgt ρ G (ε L) (p '' Iio (κ L)) (r * L) (w L ω)}) atTop (𝓝 0)

theorem assigned {r : ℕ} (hr : 0 < r) (h : RootsTo P (fun L => r * L) w (strP lam len hgt ρ)) (hD : Dn lam len ρ)
    (hG : IsOpen G) (hG0 : lam (frontier G) = 0) : Assigned P r lam len hgt ρ G w :=
  have hN : Tendsto (fun L : ℕ => r * L) atTop atTop := tendsto_id.const_mul_atTop' hr
  ⟨exists_strings hr h hD hG hG0, fun _ _ hε hF => cover_prob hN h hD hG hG0 hε hF, cover_diag hN h hD hG hG0⟩

end Prob

#print axioms lip_approx
#print axioms bl_bound
#print axioms cen_all
#print axioms cover_of_fits
#print axioms diagonal
#print axioms core_cover
#print axioms fits_prob
#print axioms cover_prob
#print axioms cover_diag
#print axioms cover_diag_empty
#print axioms exists_strings
#print axioms assigned

end XXZ.AnnalsGibbs.TBA.Asg
end
