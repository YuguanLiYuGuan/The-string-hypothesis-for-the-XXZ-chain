import Bridge.SixState
import Bridge.SixLine
import Bridge.SixDensity
import AnnalsGibbs.ClaudeTBAMainHd

/-!
Theorems 6.1 and 6.2 (13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7) in the notation of the statement files, from the
strings of the library.

The strings of `SixStrong` have centres in a space X, ℝ or ℝ/2πℤ, and heights in a space Z.  `Chart` collects the facts on the
coordinates (x,θ) ∈ X × Z of the points of ℂ/pℤ that are used for the passage; `chart_rational`, `chart_trigonometric` and
`chart_hyperbolic` are the three lines of the table 01_statement.tex, l. 45-50.  `toChoice` gives the strings of the statement
files: the centre c ∈ ℝ/2πℤ is represented by 0 < x ≤ 2π.

* `Chart.strong`: the first part of Theorem 6.1, `Strong` with the deviation e^{-h_L-1}, gives `StrongStrings` with e^{-h_L}; the
  number e covers the factor two between the maximum of the coordinate distances and the distance in ℂ/pℤ;
* `Chart.fixed`, `Chart.exp`: the deviations e^{-c_{i,K}L} of the type i over the compact sets K, and e^{-c_K L} of all types,
  give `FixedWith` and `ExpWith` with half of these exponents, for all laws and all families of strings;
* `hasDensity_of`: the third sentence, from the numbers of points in intervals; `Strong.occupied_line`, `Strong.occupied_circle`:
  the occupied positions.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Main.Regime Asg
open Raw (Dn)

/-- The strings of the library with the real centres `lift c`. -/
def toChoice {ι X : Type*} {len : ι → ℕ} {m : ℕ} (lift : X → ℝ) (S : Strings len X m) : Choice len m :=
  ⟨S.m, S.t, fun s => lift (S.c s), S.a, S.pos, S.inj⟩

/-- The coordinates (x,θ) ∈ X × Z of ℂ/pℤ: `pos` is the position of a root, `a` that of a finite point, `lift` the real
representative of a centre, `proj` the projection ℝ → X, G the set of the centres of physical roots and E the excluded points. -/
structure Chart (R : Regime) (e : Bdry) {X Z ι : Type*} [MetricSpace X] [MetricSpace Z] [MeasurableSpace X] (lam : Measure X)
    (len : ι → ℕ) (hgt : ι → ℕ → Z) (ρ : ι → X → ℝ) (θ : ι → ℕ → ℝ) (ρ' : ι → ℝ → ℝ) (G E : Set X)
    (pos : ℂ ⊕ R.E → Option (X × Z)) (a : ℂ → X × Z) (lift : X → ℝ) (proj : ℝ → X) : Prop where
  fin : ∀ x, pos (.inl x) = some (a x)
  ends : ∀ b, pos (.inr b) = none
  dist : ∀ x c i k ε, dist (a x) (c, hgt i k) ≤ ε →
    ∃ l : ℤ, ‖x - (lift c + (θ i k : ℂ) * Complex.I) - l * R.p‖ ≤ 2 * ε
  centre : ∀ c ∈ G, lift c ∈ R.centres e
  phys : ∀ x, (a x).1 ∈ G → R.Phys e x
  rest : ∀ x, ¬ (e.r = 2 ∧ R.Phys e (-x)) → (a x).1 ∈ closure G
  test : ∀ g : ℝ → ℝ, Continuous g → (∃ C, ∀ x, |g x| ≤ C) → (∀ x, g (x + R.p.re) = g x) → ∃ f : X →ᵇ ℝ,
    (∀ c, f c = g (lift c)) ∧ ∀ i, 1 ≤ len i → ∫ x in G, f x * ρ i x ∂lam = ∫ x in R.centres e, g x * ρ' i x
  inv : ∀ c, proj (lift c) = c
  cont : Continuous proj
  inner : ∀ x ∈ R.inner e, proj x ∈ G \ E

/-- 2e^{-cL} ≤ e^{-cL/2} for L ≥ 2 log 2/c. -/
theorem half_exp {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 * Real.log 2 / c ≤ n) :
    2 * Real.exp (-c * ((n+2 : ℕ) : ℝ)) ≤ Real.exp (-(c/2 * ((n+2 : ℕ) : ℝ))) := by
  have h5 : Real.log 2 ≤ c/2 * ((n+2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hc] at hn
    push_cast
    nlinarith
  calc 2 * Real.exp (-c * ((n+2 : ℕ) : ℝ)) = Real.exp (Real.log 2 + -c * ((n+2 : ℕ) : ℝ)) := by
        rw [Real.exp_add, Real.exp_log two_pos]
    _ ≤ Real.exp (-(c/2 * ((n+2 : ℕ) : ℝ))) := Real.exp_le_exp.2 (by linarith)

section Translate
variable {R : Regime} {e : Bdry} {X Z ι : Type*} [MetricSpace X] [MetricSpace Z] [MeasurableSpace X]
  {lam : Measure X} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {θ : ι → ℕ → ℝ} {ρ' : ι → ℝ → ℝ} {G E : Set X}
  {pos : ℂ ⊕ R.E → Option (X × Z)} {a : ℂ → X × Z} {lift : X → ℝ} {proj : ℝ → X}
  (C : Chart R e lam len hgt ρ θ ρ' G E pos a lift proj)
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {S : ∀ L (ω : Ω (L-2)), Strings len X (m (L-2) ω)}
include C

theorem Chart.finite {i : ℂ ⊕ R.E} {q : X × Z} (h : pos i = some q) : ∃ x, i = .inl x ∧ a x = q := by
  rcases i with x | b
  · exact ⟨x, rfl, Option.some.inj ((C.fin x).symm.trans h)⟩
  · rw [C.ends] at h; cases h

/-- Theorem A(ii) for the strings `toChoice lift S`. -/
theorem Chart.cover (hS : CoveredBy (fun L => P (L-2)) e.r lam len hgt ρ G (fun L ω i => pos (w (L-2) ω i)) S) :
    R.StringsCover P e w len θ ρ' fun n ω => toChoice lift (S (n+2) ω) := by
  classical
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun j hj g hg1 hg2 hg3 ε hε => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat 2).2 (hS.dev (ε/2) (by positivity))) (fun _ => zero_le)
      fun n => measure_mono fun ω hω h3 => hω ?_
    intro s
    refine ⟨C.centre _ (h3.1 s), fun k => ?_⟩
    obtain ⟨q, h4, h5, h6⟩ := h3.2 s k
    obtain ⟨x, h7, rfl⟩ := C.finite h4
    obtain ⟨l, hl⟩ := C.dist x _ _ _ _ h6
    exact ⟨x, h7, C.phys x h5, l, by rwa [mul_div_cancel₀ _ two_ne_zero] at hl⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat 2).2 (hS.rest ε hε)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    rw [mem_ofPred_eq] at hω
    refine hω.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (ncard_le_ncard ?_ (toFinite _))) (Nat.cast_nonneg _))
    rintro i ⟨h3, h4⟩
    refine ⟨h3, fun q hq => ?_⟩
    obtain ⟨x, h5, rfl⟩ := C.finite hq
    exact C.rest x fun h6 => h4 ⟨x, h5, h6⟩
  · obtain ⟨f, f1, f2⟩ := C.test g hg1 hg2 hg3
    refine ((tendsto_add_atTop_iff_nat 2).2 (hS.cen j hj f ε hε)).congr fun n => ?_
    congr 1
    ext ω
    change ε ≤ |(S (n+2) ω).sum j f / _ - _| ↔ ε ≤ |_ / _ - _|
    rw [f2 j hj]
    unfold Strings.sum
    rw [Finset.sum_filter]
    simp only [f1]
    rfl

/-- A string whose members are at a distance at most δ from their ideal positions in X × Z. -/
theorem Chart.tight {m : ℕ} {r : Fin m → ℂ ⊕ R.E} {S : Strings len X m} {δ δ' : ℝ} {s : Fin S.m}
    (h : ∀ k, ∃ q, pos (r (S.a s k)) = some q ∧ Dist.dist q (S.c s, hgt (S.t s) (k+1)) ≤ δ) (hδ : 2 * δ ≤ δ') :
    R.Tight θ r (toChoice lift S) δ' s := fun k => by
  obtain ⟨q, h1, h2⟩ := h k
  obtain ⟨x, h3, rfl⟩ := C.finite h1
  obtain ⟨l, hl⟩ := C.dist x _ _ _ _ h2
  exact ⟨x, h3, l, hl.trans hδ⟩

/-- **Theorem 6.1, first sentence, in the notation of the statement files.** -/
theorem Chart.strong {Pos : ∀ L, Ω (L-2) → ι → X → Prop} {h : ℕ → ℝ}
    (hS : Strong (fun L => P (L-2)) e.r lam len hgt ρ G (fun L ω i => pos (w (L-2) ω i)) Pos (fun L => h L + 1) S)
    {A : ∀ n, Ω n → ι → Set ℝ} (hA : ∀ n (ω : Ω n) i c, c ∈ G → Pos (n+2) ω i c → lift c ∈ A n ω i) :
    StrongStrings R P e w len θ ρ' A h fun n ω => toChoice lift (S (n+2) ω) := by
  have h2 := fun {f : ℕ → ENNReal} (h : Tendsto f atTop (𝓝 0)) => (tendsto_add_atTop_iff_nat (f := f) 2).2 h
  refine ⟨C.cover hS.cover, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 hS.dev) (fun _ => zero_le) fun n =>
      measure_mono fun ω hω h3 => hω fun s => C.tight (fun k => ?_) (?_ : 2 * Real.exp (-(h (n+2) + 1)) ≤ _)
    · obtain ⟨q, h4, -, h5⟩ := h3.2 s k
      exact ⟨q, h4, h5⟩
    · rw [show -(h (n+2) + 1) = -h (n+2) + -1 by ring, Real.exp_add, Real.exp_neg 1, mul_comm 2, mul_assoc]
      refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
      rw [inv_mul_le_iff₀ (Real.exp_pos 1), mul_one]
      linarith [Real.add_one_le_exp 1]
  · have h3 := (h2 hS.pos).add (h2 (hS.cover.dev 1 one_pos))
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n =>
      (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra h4
    obtain ⟨h5, h6⟩ := not_or.1 h4
    exact hω fun s => hA n ω _ _ ((not_not.1 h6).1 s) (not_not.1 h5 s)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 hS.sep) (fun _ => zero_le) fun n =>
      measure_mono fun ω hω h3 => hω fun s s' h4 h5 => h3 s s' h4 ?_
    have h6 := congrArg proj h5
    exact (C.inv _).symm.trans (h6.trans (C.inv _))

/-- The exponential deviation of the strings of the type i with centres in the image of [a₁,a₂]. -/
theorem Chart.near {i : ι} {a₁ a₂ c : ℝ} (hc : 0 < c) (h : Tendsto (fun L => P (L-2) {ω |
      ¬ (S L ω).NearOn hgt (fun j => pos (w (L-2) ω j)) i (proj '' Icc a₁ a₂) (Real.exp (-c * L))}) atTop (𝓝 0)) :
    Tendsto (fun n => P n {ω | ¬ ∀ s, (toChoice lift (S (n+2) ω)).typ s = i →
      (toChoice lift (S (n+2) ω)).cen s ∈ Icc a₁ a₂ →
        R.Tight θ (w n ω) (toChoice lift (S (n+2) ω)) (Real.exp (-(c/2 * (n+2 : ℕ)))) s}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((tendsto_add_atTop_iff_nat 2).2 h)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * Real.log 2 / c)] with n hn
  exact measure_mono fun ω hω h2 => hω fun s h3 h4 => C.tight (fun k => h2 s h3 ⟨_, h4, C.inv _⟩ k) (half_exp hc hn)

/-- **Theorem 6.2 in the notation of the statement files.** -/
theorem Chart.fixed {c : ι → Set X → ℝ} (hc : ∀ i K, 0 < c i K) (h : ∀ i, ∀ K : Set X, IsCompact K → K ⊆ G \ E →
      Tendsto (fun L => P (L-2) {ω | ¬ (S L ω).NearOn hgt (fun j => pos (w (L-2) ω j)) i K (Real.exp (-c i K * L))})
        atTop (𝓝 0)) :
    FixedWith R P e w len θ (fun j a₁ a₂ => c j (proj '' Icc a₁ a₂) / 2) fun n ω => toChoice lift (S (n+2) ω) :=
  fun j _ _ _ ha => C.near (hc j _) (h j _ (isCompact_Icc.image C.cont) (image_subset_iff.2 fun x hx => C.inner x (ha hx)))

/-- **Theorem 6.1, second sentence, in the notation of the statement files.** -/
theorem Chart.exp {c : Set X → ℝ} (hc : ∀ K, 0 < c K) (h : ∀ K : Set X, IsCompact K → K ⊆ G \ E →
      Tendsto (fun L => P (L-2) {ω | ¬ ∀ i, (S L ω).NearOn hgt (fun j => pos (w (L-2) ω j)) i K (Real.exp (-c K * L))})
        atTop (𝓝 0)) :
    ExpWith R P e w len θ (fun a₁ a₂ => c (proj '' Icc a₁ a₂) / 2) fun n ω => toChoice lift (S (n+2) ω) := fun a₁ a₂ ha => by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((tendsto_add_atTop_iff_nat 2).2 (h _
    (isCompact_Icc.image C.cont) (image_subset_iff.2 fun x hx => C.inner x (ha hx)))) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * Real.log 2 / c (proj '' Icc a₁ a₂))] with n hn
  exact measure_mono fun ω hω h2 => hω fun s h4 => C.tight (fun k => h2 _ s rfl ⟨_, h4, C.inv _⟩ k) (half_exp (hc _) hn)

end Translate

/-! ### The three regimes -/

section Regimes
variable {e : Bdry} {ι : Type*} {len : ι → ℕ} {θ : ι → ℕ → ℝ}

theorem halfR_centres (R : Regime) (e : Bdry) (h1 : R.X = univ) (h2 : R.Xo = Ioi 0) : halfR (e.toEnds 0) = R.centres e := by
  cases e with
  | periodic φ => exact h1.symm
  | opened gm gp rev => exact h2.symm

/-- Δ = 1. -/
theorem chart_rational (e : Bdry) (len : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → ℝ → ℝ) :
    Chart rational e volume len θ ρ θ ρ (halfR (e.toEnds 0)) {0} (fun i => posR (toSph i)) (fun x => (x.re, x.im)) id id := by
  have hc : halfR (e.toEnds 0) = rational.centres e := halfR_centres _ e rfl rfl
  refine ⟨fun _ => rfl, fun _ => rfl, fun x c i k ε h => ⟨0, ?_⟩, fun c h => hc ▸ h, fun x h => ⟨0, ?_⟩, fun x h => ?_,
    fun g h1 ⟨C, h2⟩ _ => ⟨BoundedContinuousFunction.ofNormedAddCommGroup g h1 C h2, fun _ => rfl,
      fun i _ => by rw [hc]; rfl⟩, fun _ => rfl, continuous_id, fun x hx => ⟨hc ▸ hx.1, fun h => hx.2 0 ?_⟩⟩
  · rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h
    refine norm_two ?_ ?_
    · simpa using h.1
    · simpa using h.2
  · change x.re + ((0:ℤ):ℝ) * (0:ℂ).re ∈ _
    rw [Complex.zero_re, mul_zero, add_zero]
    exact hc ▸ h
  · rw [hc]
    cases e with
    | periodic φ => exact subset_closure (mem_univ _)
    | opened gm gp rev =>
      change x.re ∈ closure (Ioi 0)
      rw [closure_Ioi, mem_Ici]
      by_contra h1
      refine h ⟨rfl, 0, ?_⟩
      change (-x).re + ((0:ℤ):ℝ) * (0:ℂ).re ∈ Ioi 0
      rw [Complex.zero_re, mul_zero, add_zero, Complex.neg_re, mem_Ioi]
      linarith [not_le.1 h1]
  · rw [mem_singleton_iff, id] at h
    rw [h]; simp

/-- 0 ≤ Δ < 1. -/
theorem chart_hyperbolic (α : ℝ) (e : Bdry) (len : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → ℝ → ℝ) :
    Chart (hyperbolic α) e volume len (fun i k => ((θ i k : ℝ) : Circ)) ρ θ ρ (halfR (e.toEnds 0)) {0} posP
      (fun x => (x.re, ((x.im : ℝ) : Circ))) id id := by
  have hc : halfR (e.toEnds 0) = (hyperbolic α).centres e := halfR_centres _ e rfl rfl
  have hp : (hyperbolic α).p.re = 0 := by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp
  have hp2 : (hyperbolic α).p.im = 2 * π := by change (((2 * π : ℝ) : ℂ) * Complex.I).im = 2 * π; simp
  refine ⟨fun _ => rfl, fun _ => rfl, fun x c i k ε h => ?_, fun c h => hc ▸ h, fun x h => ⟨0, ?_⟩, fun x h => ?_,
    fun g h1 ⟨C, h2⟩ _ => ⟨BoundedContinuousFunction.ofNormedAddCommGroup g h1 C h2, fun _ => rfl,
      fun i _ => by rw [hc]; rfl⟩, fun _ => rfl, continuous_id, fun x hx => ⟨hc ▸ hx.1, fun h => hx.2 0 ?_⟩⟩
  · rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h
    obtain ⟨l, hl⟩ := circ_dist h.2
    refine ⟨l, norm_two ?_ ?_⟩
    · simpa [hp] using h.1
    · simpa [hp2] using hl
  · rw [hp, mul_zero, add_zero]
    exact hc ▸ h
  · rw [hc]
    cases e with
    | periodic φ => exact subset_closure (mem_univ _)
    | opened gm gp rev =>
      change x.re ∈ closure (Ioi 0)
      rw [closure_Ioi, mem_Ici]
      by_contra h1
      refine h ⟨rfl, 0, ?_⟩
      rw [hp, mul_zero, add_zero, Complex.neg_re]
      change 0 < -x.re
      linarith [not_le.1 h1]
  · rw [mem_singleton_iff, id] at h
    rw [h]; simp

/-- Δ > 1. -/
theorem chart_trigonometric (Δ : ℝ) (e : Bdry) (len : ι → ℕ) (θ : ι → ℕ → ℝ) (ρ : ι → Circ → ℝ) :
    Chart (trigonometric Δ) e volume len θ ρ θ (fun i x => ρ i (x : Circ)) (halfC (e.toEnds 0)) {0, ((π:ℝ) : Circ)} posC
      (fun x => (((x.re : ℝ) : Circ), x.im)) rep fun x => (x : Circ) := by
  have hpi := Real.pi_pos
  have hp : (trigonometric Δ).p.re = 2 * π := Complex.ofReal_re _
  have hp2 : (trigonometric Δ).p.im = 0 := Complex.ofReal_im _
  refine ⟨fun _ => rfl, fun _ => rfl, fun x c i k ε h => ?_, fun c h => ?_, fun x h => ?_, fun x h => ?_,
    fun g h1 ⟨C, h2⟩ h3 => ?_, rep_coe, AddCircle.continuous_mk' _, fun x hx => ⟨?_, fun h => ?_⟩⟩
  · rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h
    have h4 := h.1
    rw [← rep_coe c] at h4
    obtain ⟨l, hl⟩ := circ_dist h4
    refine ⟨l, norm_two ?_ ?_⟩
    · simpa [hp] using hl
    · simpa [hp2] using h.2
  · cases e with
    | periodic φ => exact rep_mem c
    | opened gm gp rev =>
      obtain ⟨y, hy, rfl⟩ := h
      change rep (y : Circ) ∈ Ioo 0 π
      rw [rep_eq ⟨hy.1, by linarith [hy.2]⟩]; exact hy
  · unfold Phys
    rw [hp]
    cases e with
    | periodic φ =>
      obtain ⟨k, hk⟩ := coe_eq (rep_coe ((x.re : ℝ) : Circ)).symm
      exact ⟨k, hk ▸ rep_mem _⟩
    | opened gm gp rev =>
      obtain ⟨y, hy, h4⟩ := h
      obtain ⟨k, hk⟩ := coe_eq h4.symm
      exact ⟨k, hk ▸ hy⟩
  · cases e with
    | periodic φ => exact subset_closure (mem_univ _)
    | opened gm gp rev =>
      -- the representative in (-π, π]
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc (show 0 < 2 * π by positivity) x.re (-π)
      rw [zsmul_eq_mul] at hk
      have h4 : 0 ≤ x.re + k * (2 * π) := by
        by_contra h5
        refine h ⟨rfl, -k, ?_⟩
        rw [hp, Complex.neg_re, Int.cast_neg]
        constructor <;> linarith [not_le.1 h5, hk.1]
      have h5 : ((x.re : ℝ) : Circ) = ((x.re + k * (2 * π) : ℝ) : Circ) := (coe_add_int x.re k).symm
      change ((x.re : ℝ) : Circ) ∈ closure ((fun x : ℝ => (x : Circ)) '' Ioo 0 π)
      rw [h5]
      refine image_closure_subset_closure_image (AddCircle.continuous_mk' (2 * π)) ⟨_, ?_, rfl⟩
      rw [closure_Ioo hpi.ne]
      exact ⟨h4, by linarith [hk.2]⟩
  · have h4 : Function.Periodic g (2 * π) := fun x => by have := h3 x; rwa [hp] at this
    let f : Circ → ℝ := h4.lift
    have h5 : ∀ x : ℝ, f (x : Circ) = g x := h4.lift_coe
    have h6 : Continuous f := continuous_coinduced_dom.2 (h1.congr fun x => (h5 x).symm)
    have h7 : ∀ c, f c = g (rep c) := fun c => by rw [← h5, rep_coe]
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f h6 C fun c => by rw [h7]; exact h2 _, h7, fun i _ => ?_⟩
    change ∫ x in _, f x * ρ i x = _
    cases e with
    | periodic φ =>
      change ∫ x in univ, f x * ρ i x = ∫ x in Ioc 0 (2 * π), g x * ρ i (x : Circ)
      rw [setIntegral_univ, ← AddCircle.integral_preimage (2 * π) 0, zero_add]
      simp only [h5]
    | opened gm gp rev =>
      change ∫ x in halfC (.op gm gp), f x * ρ i x = ∫ x in Ioo 0 π, g x * ρ i (x : Circ)
      rw [halfC_integral gm gp fun x => f x * ρ i x]
      simp only [h5]
  · cases e with
    | periodic φ => exact mem_univ _
    | opened gm gp rev => exact ⟨x, hx.1, rfl⟩
  · have h1 := hx.2
    simp only [hp] at h1
    rcases h with h | h
    · obtain ⟨k, hk⟩ := coe_eq (x := 0) (y := x) (by rw [h]; exact AddCircle.coe_zero _)
      exact h1 (2 * k) (by push_cast; linarith)
    · obtain ⟨k, hk⟩ := coe_eq (x := π) (y := x) (h : (x : Circ) = _).symm
      exact h1 (2 * k + 1) (by push_cast; linarith)

end Regimes

/-! ### The densities -/

section Density
variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry}

/-- **Theorem 6.1, third sentence, in the notation of the statement files**, from the numbers of points in intervals. -/
theorem hasDensity_of {A : ∀ n, Ω n → Set ℝ} {A' : ∀ L, Ω (L-2) → Set ℝ} {T : ℝ → ℝ}
    (hA : ∀ n (ω : Ω n), ∀ x ∈ R.inner e, x ∈ A' (n+2) ω ↔ x ∈ A n ω) (h : ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → Icc a₁ a₂ ⊆ R.inner e →
      NumLim (fun L => P (L-2)) (fun L => e.r * L) (fun L ω => {x ∈ Icc a₁ a₂ | x ∈ A' L ω}) (∫ x in Icc a₁ a₂, T x)) :
    HasDensity R P e A T := fun a₁ a₂ h1 h2 ε hε => by
  refine ((tendsto_add_atTop_iff_nat 2).2 (h a₁ a₂ h1 h2 ε hε)).congr fun n => ?_
  rw [intervalIntegral.integral_of_le h1, ← integral_Icc_eq_integral_Ioc]
  have e1 : ∀ ω : Ω n, {x ∈ Icc a₁ a₂ | x ∈ A' (n+2) ω} = A n ω ∩ Icc a₁ a₂ := fun ω => by
    ext x
    exact ⟨fun h3 => ⟨(hA n ω x (h2 h3.1)).1 h3.2, h3.1⟩, fun h3 => ⟨h3.2, (hA n ω x (h2 h3.2)).2 h3.1⟩⟩
  simp only [← e1]
  rfl

variable {ι Z : Type*} [Countable ι] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {len : ι → ℕ} {hgt : ι → ℕ → Z}
  {m : ∀ n, Ω n → ℕ} {h : ℕ → ℝ} {i : ι}

/-- **The density of the occupied positions for real centres** is ρ_i per rL. -/
theorem Strong.occupied_line {ρ : ι → ℝ → ℝ} {G : Set ℝ} {w : ∀ L (ω : Ω (L-2)), Fin (m (L-2) ω) → Option (ℝ × Z)}
    {S : ∀ L (ω : Ω (L-2)), Strings len ℝ (m (L-2) ω)} {Pos : ∀ L, Ω (L-2) → ι → ℝ → Prop}
    (hS : Strong (fun L => P (L-2)) e.r volume len hgt ρ G w Pos h S) (hD : Dn volume len ρ) (hi : 1 ≤ len i)
    (hG : R.inner e ⊆ G) : HasDensity R P e (occupiedBy (fun n ω => toChoice id (S (n+2) ω)) i) (ρ i) :=
  hasDensity_of (A' := fun L ω => {x | ∃ s, (S L ω).t s = i ∧ (S L ω).c s = x}) (fun _ _ _ _ => Iff.rfl) fun _ _ _ ha =>
    hS.centres_line e.r_pos hD hi (ha.trans hG)

theorem inner_trigonometric (Δ : ℝ) (e : Bdry) {x : ℝ} (hx : x ∈ (trigonometric Δ).inner e) : 0 < x ∧ x < 2 * π := by
  have h1 : 0 < x ∧ x ≤ 2 * π := by
    cases e with
    | periodic φ => exact hx.1
    | opened gm gp rev => exact ⟨hx.1.1, by linarith [hx.1.2, Real.pi_pos]⟩
  refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h2 => hx.2 2 ?_⟩
  rw [show (trigonometric Δ).p.re = 2 * π from Complex.ofReal_re _, h2]
  push_cast; ring

/-- **The density of the occupied positions for Δ > 1** is ρ_i per rL. -/
theorem Strong.occupied_circle {Δ : ℝ} {ρ : ι → Circ → ℝ} {w : ∀ L (ω : Ω (L-2)), Fin (m (L-2) ω) → Option (Circ × Z)}
    {S : ∀ L (ω : Ω (L-2)), Strings len Circ (m (L-2) ω)} {Pos : ∀ L, Ω (L-2) → ι → Circ → Prop}
    (hS : Strong (fun L => P (L-2)) e.r volume len hgt ρ (halfC (e.toEnds 0)) w Pos h S) (hD : Dn volume len ρ)
    (hi : 1 ≤ len i) :
    HasDensity (trigonometric Δ) P e (occupiedBy (fun n ω => toChoice rep (S (n+2) ω)) i) fun x => ρ i (x : Circ) := by
  refine hasDensity_of (A' := fun L ω => {x | ∃ s, (S L ω).t s = i ∧ (S L ω).c s = (x : Circ)}) (fun n ω x hx => ?_)
    fun a₁ a₂ h12 ha => hS.centres_circle e.r_pos hD hi (inner_trigonometric Δ e (ha (left_mem_Icc.2 h12))).1
      (inner_trigonometric Δ e (ha (right_mem_Icc.2 h12))).2 ?_
  · have h1 := inner_trigonometric Δ e hx
    refine exists_congr fun s => and_congr_right fun _ => ⟨fun h2 => ?_, fun h2 => ?_⟩
    · change rep _ = x
      rw [h2, rep_eq ⟨h1.1, h1.2.le⟩]
    · rw [← rep_coe ((S (n+2) ω).c s)]
      exact congrArg _ h2
  · rintro _ ⟨x, hx, rfl⟩
    cases e with
    | periodic φ => exact mem_univ _
    | opened gm gp rev => exact ⟨x, (ha hx).1, rfl⟩

end Density

#print axioms Chart.strong
#print axioms Chart.fixed
#print axioms Chart.exp
#print axioms chart_rational
#print axioms chart_hyperbolic
#print axioms chart_trigonometric
#print axioms hasDensity_of
#print axioms Strong.occupied_line
#print axioms Strong.occupied_circle
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
