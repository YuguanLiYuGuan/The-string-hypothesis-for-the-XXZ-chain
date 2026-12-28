import Bridge.SixTwo
import Bridge.SixProb
import AnnalsGibbs.ClaudeTBAFrac

/-!
Theorem 6.1, second sentence: exponentially small deviations for a finite table of types, 13b_precision.tex:329-353, in
probability.

`exp_of_contours`: let T be the finite set of all types, and let the contours of `Trunc.Contours` be given on an interval
[a₁,a₂] of centres.  There is c > 0, depending on this interval only, such that for every [x₁,x₂] ⊂ [a₁,a₂] and every δ > 0, with
probability tending to one, there are strings over (x₁,x₂) of all types with the deviation e^{-cL} and the numbers
N∫ρ_i + O(δN), whose centres are available positions, different for the strings of one type.  `piece_sub` gives the same for the
strings with a type in a given subset.  This is the hypothesis `hP` of `exp_line_uniform`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Metric Function
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc
open Har (Rect Rect_open)
open Inv (CRect)
open XXZ.Step70.Angles

/-! ### The strings with a type in a subset -/

section Sub
variable {X Z ι : Type*} {len : ι → ℕ} {n : ℕ}

theorem sub_sum (S : Strings len X n) {A : Finset (Fin S.m)} {i : ι} (hA : ∀ s, S.t s = i → s ∈ A) (f : X → ℝ) :
    (S.sub A).sum i f = S.sum i f := by
  classical
  unfold Strings.sum
  change ∑ s ∈ Finset.univ.filter (fun s : Fin A.card => S.t (A.orderEmbOfFin rfl s) = i),
    f (S.c (A.orderEmbOfFin rfl s)) = _
  have e : Finset.univ.filter (fun s => S.t s = i) =
      (Finset.univ.filter fun s : Fin A.card => S.t (A.orderEmbOfFin rfl s) = i).map (A.orderEmbOfFin rfl).toEmbedding := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · intro h
      obtain ⟨s', hs'⟩ : s ∈ range (A.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hA s h
      exact ⟨s', hs' ▸ h, hs'⟩
    · rintro ⟨s', h, rfl⟩
      exact h
  have e' : (Finset.univ.filter fun s => S.t s = i) =
      @Finset.filter _ (fun s => S.t s = i) (Classical.decPred _) Finset.univ := by congr
  rw [← e', e, Finset.sum_map]
  rfl

variable [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Z] {lam : Measure X} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ}
  {T T' : Finset ι} {J : Set X} {N : ℕ} {w : Fin n → Option (X × Z)} {η δ : ℝ}

open Classical in
/-- The strings with a type in T' ⊂ T. -/
theorem OnPiece.sub {S : Strings len X n} (h : OnPiece lam len hgt ρ T J N w η δ S) (hT : T' ⊆ T) :
    OnPiece lam len hgt ρ T' J N w η δ (S.sub (Finset.univ.filter fun s => S.t s ∈ T')) where
  typ s := ⟨(Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (Finset.univ.filter fun s => S.t s ∈ T') rfl s)).2, (h.typ _).2⟩
  near s k := h.near _ k
  num i hi := by
    rw [sub_sum S (i := i) fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hs]; exact hi⟩]
    exact h.num i (hT hi)

theorem Sep.sub {S : Strings len X n} (h : Sep S) (A : Finset (Fin S.m)) : Sep (S.sub A) := fun _ _ h1 h2 =>
  (A.orderEmbOfFin rfl).injective (h _ _ h1 h2)

/-- **The event form for a subset of the types.** -/
theorem piece_sub {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
    {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {N : ℕ → ℕ} {η : ℕ → ℝ} {Φ : ∀ L, Ω L → ι → X → Prop} (hT : T' ⊆ T)
    (H : Tendsto (fun L => P L {ω | ¬ ∃ S : Strings len X (n L ω), OnPiece lam len hgt ρ T J (N L) (w L ω) (η L) δ S ∧
      (∀ s, Φ L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0)) :
    Tendsto (fun L => P L {ω | ¬ ∃ S : Strings len X (n L ω), OnPiece lam len hgt ρ T' J (N L) (w L ω) (η L) δ S ∧
      (∀ s, Φ L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) fun L =>
    measure_mono fun ω hω h1 => hω ?_
  obtain ⟨S, h2, h3, h4⟩ := h1
  exact ⟨_, h2.sub hT, fun s => h3 _, h4.sub _⟩
end Sub

/-! ### The second scale in probability -/

section Prob
variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {φ : ℝ → X} {ψ : ℝ → Z} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {T : Finset ι} {E : ι → Finset Z} {Ω : ℕ → Type*}
  [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)} {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {q : ℕ}

/-- The mass of the strings near the ends of an interval of centres. -/
theorem inner_interval (hC : Coord φ ψ) (hD : Dn lam len ρ) {x₁ x₂ : ℝ} (hJ0 : lam (frontier (φ '' Ioo x₁ x₂)) = 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ s : ℝ, 0 < s ∧
      (strP lam len hgt ρ).real ((closure (φ '' Ioo x₁ x₂) \ φ '' Ioo (x₁ + s) (x₂ - s)) ×ˢ univ) ≤ δ := by
  have h0 := rest_mass (hgt := hgt) hD hJ0 (U := fun k : ℕ => φ '' Ioo (x₁ + 1 / ((k:ℝ) + 1)) (x₂ - 1 / ((k:ℝ) + 1)))
    (fun k => hC.opn _ _) (fun k k' hk => image_mono fun x hx => ?_) ?_
  · obtain ⟨k, hk⟩ := (h0.eventually_le_const hδ).exists
    exact ⟨1 / ((k:ℝ) + 1), Nat.one_div_pos_of_nat, hk⟩
  · have h1 := Nat.one_div_le_one_div (α := ℝ) hk
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
    have h1 := hk.trans_le (min_le_left _ _)
    have h2 := hk.trans_le (min_le_right _ _)
    exact mem_iUnion.2 ⟨k, mem_image_of_mem φ ⟨by linarith, by linarith⟩⟩

/-- Small positive numbers. -/
theorem ev_small {x : ℝ} (hx : 0 < x) : ∀ᶠ y in 𝓝[>] (0:ℝ), y ≤ x :=
  Filter.mem_of_superset (Ioo_mem_nhdsGT hx) fun _ hy => hy.2.le

/-- The smallness conditions of the second scale hold with probability tending to one (they concern L only). -/
theorem two_likely {h : ℕ → ℝ} (hh : Tendsto (fun L : ℕ => (L:ℝ) * Real.exp (-h L)) atTop (𝓝 0)) {b₀ M γ c ε₀ τ s ε : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (hM : 1 ≤ M) (hq : 0 < q) {k : ℕ} (hk : 2 * k * c < γ/2) (hε₀ : 0 < ε₀) (hτ : 0 < τ) (hs : 0 < s)
    (hε : 0 < ε) :
    ∀ᶠ a : Σ L, Ω L in likely P, (3 * Real.exp (-(γ/2 * a.1)) / b₀ < τ ∧ M * (3 * Real.exp (-(γ/2 * a.1))) / b₀^2 < τ) ∧
      (4 * k + 3 / b₀) * Real.exp (-(c/2 * a.1)) ≤ 1 ∧ Real.exp (-(γ/2 * a.1)) ≤ ε₀ ∧
      Real.exp (-((γ/2 - 2 * k * c) * a.1)) ≤ ε₀ ∧ 4 * Real.exp (-(c/2) * a.1) ≤ s ∧ Real.exp (-h a.1) ≤ ε ∧
      Real.exp (-h a.1) < 1 / (((q * a.1 : ℕ) : ℝ) * M) ∧ (1:ℝ) ≤ a.1 := by
  have hL : Tendsto (fun a : Σ L, Ω L => (a.1 : ℝ)) (likely P) atTop := likely_fst P tendsto_natCast_atTop_atTop
  have hexp : ∀ x : ℝ, 0 < x → Tendsto (fun a : Σ L, Ω L => Real.exp (-(x * a.1))) (likely P) (𝓝 0) := fun x hx =>
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop hx)
  have hha : Tendsto (fun a : Σ L, Ω L => (a.1 : ℝ) * Real.exp (-h a.1)) (likely P) (𝓝 0) := likely_fst P hh
  have b0 : Tendsto (fun a : Σ L, Ω L => 3 * Real.exp (-(γ/2 * a.1)) / b₀) (likely P) (𝓝 0) := by
    simpa using ((hexp (γ/2) (by linarith)).const_mul 3).div_const b₀
  have b1 : Tendsto (fun a : Σ L, Ω L => M * (3 * Real.exp (-(γ/2 * a.1))) / b₀^2) (likely P) (𝓝 0) := by
    simpa using (((hexp (γ/2) (by linarith)).const_mul 3).const_mul M).div_const (b₀^2)
  have b3 : Tendsto (fun a : Σ L, Ω L => (4 * k + 3 / b₀) * Real.exp (-(c/2 * a.1))) (likely P) (𝓝 0) := by
    simpa using (hexp (c/2) (by linarith)).const_mul (4 * (k:ℝ) + 3 / b₀)
  have hqM : (0:ℝ) < q * M := mul_pos (Nat.cast_pos.2 hq) (by linarith)
  filter_upwards [b0.eventually_lt_const hτ, b1.eventually_lt_const hτ, b3.eventually_le_const zero_lt_one,
    (hexp (γ/2) (by linarith)).eventually_le_const hε₀, (hexp (γ/2 - 2 * k * c) (by linarith)).eventually_le_const hε₀,
    (hexp (c/2) (by linarith)).eventually_le_const (show 0 < s/4 by linarith), hha.eventually_lt_const hε,
    hha.eventually_lt_const (one_div_pos.2 hqM), hL.eventually_ge_atTop 1] with a e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hx := Real.exp_pos (-h a.1)
  refine ⟨⟨e1, e2⟩, e3, e4, e5, ?_, ?_, ?_, e9⟩
  · rw [neg_mul]
    linarith
  · nlinarith
  · rw [lt_div_iff₀ hqM] at e8
    rw [lt_div_iff₀ (by push_cast; positivity)]
    push_cast
    linarith

set_option maxHeartbeats 1600000 in
/-- **Exponential deviations for a finite table** (Theorem 6.1, second sentence; 13b_precision.tex:329-353).  T contains all types
(`hT`).  On the interval [a₁,a₂] of centres the common contours of both scales are given (`hc`), the bounds of the phases
(`hPh`), |Ψ_i| = 1 + O(e^{-γL/2}) on the axis (`hMod`), the counts and the assignment for the sets whose frontiers carry the
estimates of the contours (`hLoc`), and the points of the contours: they contain the roots (`hp`) and consist of the translates of
the roots by the heights θ_v and of the zeros of the functions 1 + Ψ_i (`hF`).  The sequence h is that of the first scale,
Le^{-h_L} → 0; it does not occur in the conclusion.  The exponent c depends on the interval [a₁,a₂] only. -/
theorem exp_of_contours (hC : Coord φ ψ) (hq : 0 < q) (hR : RootsTo P (fun L => q * L) w (strP lam len hgt ρ))
    (hD : Dn lam len ρ) (hT : ∀ i, i ∈ T ↔ 1 ≤ len i)
    (hE : ∀ i ∈ T, ∀ i', (mult len hgt i' {hgt i (len i)} : ℤ) - ∑ θ ∈ E i, (mult len hgt i' {θ} : ℤ) =
      open Classical in if i' = i then 1 else 0)
    {a₁ a₂ : ℝ} (hφ : InjOn φ (Ioo a₁ a₂)) {h : ℕ → ℝ} (hh : Tendsto (fun L : ℕ => (L:ℝ) * Real.exp (-h L)) atTop (𝓝 0))
    {κ' : (Σ L, Ω L) → Type*} [∀ a, Fintype (κ' a)] {p : ∀ a, κ' a → ℂ} {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {𝒢 : (Σ L, Ω L) → ℝ → ℝ → ℂ → Prop}
    (hc : Contours (likely P) (fun a => a.1) (fun a => h a.1) p (CRect a₁ a₂ 0 τ) γ 𝒢)
    {Ψ : ι → (Σ L, Ω L) → ℂ → ℂ} {σ : ι → ℝ} (hσ : ∀ i, σ i * σ i = 1) {b₀ M : ℝ} (hb : 0 < b₀)
    (hPh : ∀ᶠ a in likely P, ∀ i ∈ T, PhaseOn (Rect a₁ a₂ 0 τ) (σ i) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ i a))
    (hMod : ∀ᶠ a in likely P, ∀ i ∈ T, ∀ x ∈ Ioo (a₁ - τ) (a₂ + τ), |Real.log ‖Ψ i a x‖| ≤ 3 * Real.exp (-(γ/2 * a.1)))
    {ε₀ η₀ : ℝ} (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀)
    (hLoc : ∀ᶠ a : Σ L, Ω L in likely P, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ D, IsCompact D → D ⊆ CRect a₁ a₂ 0 τ →
      (∀ z ∈ frontier D, 𝒢 a ε η₀ z) → ∃ m, Loc φ ψ len hgt T E (w a.1 a.2) (fun i => Ψ i a) D m)
    (hp : ∀ᶠ a : Σ L, Ω L in likely P, ∀ θ ∈ heights len hgt T E, ∀ j, ∀ z ∈ CRect a₁ a₂ 0 τ,
      w a.1 a.2 j = some (φ z.re, ψ z.im + θ) → ∃ k, p a k = z) {𝕍 : Type*} [Fintype 𝕍] {θ : 𝕍 → Z}
    (hF : ∀ᶠ a : Σ L, Ω L in likely P, ∃ F, Listed φ ψ (w a.1 a.2) θ T (fun i => Ψ i a) (CRect a₁ a₂ 0 τ) (p a) F) :
    ∃ c : ℝ, 0 < c ∧ ∀ x₁ x₂ : ℝ, a₁ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ a₂ → lam (frontier (φ '' Ioo x₁ x₂)) = 0 → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun L => P L {ω | ¬ ∃ S : Strings len X (n L ω),
        OnPiece lam len hgt ρ T (φ '' Ioo x₁ x₂) (q * L) (w L ω) (Real.exp (-c * L)) δ S ∧
          (∀ s, ∃ x ∈ Ioo x₁ x₂, S.c s = φ x ∧ Pos (Ψ (S.t s) ⟨L, ω⟩) x) ∧ Sep S}) atTop (𝓝 0) := by
  classical
  have : IsFiniteMeasure (strP lam len hgt ρ) := strT_finite hD fun _ _ => strP_meas _ _
  -- the exponent
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, s₀ = Fintype.card 𝕍 * ∑ i ∈ T, len i + T.card := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂, hc₂'⟩ : ∃ c₂ : ℝ, 0 < c₂ ∧ (2 * (s₀:ℝ) + 1) * c₂ = γ/4 :=
    ⟨γ / (4 * (2 * s₀ + 1)), by positivity, by field_simp⟩
  have hc₃ : 0 ≤ (s₀:ℝ) * c₂ := mul_nonneg (Nat.cast_nonneg _) hc₂.le
  refine ⟨c₂/2, by positivity, fun x₁ x₂ ha₁ h12 ha₂ hJ0 δ hδ => ?_⟩
  obtain ⟨M', hM', hM1⟩ : ∃ M' : ℝ, M ≤ M' ∧ 1 ≤ M' := ⟨max M 1, le_max_left _ _, le_max_right _ _⟩
  have hM0 : 0 < M' := by linarith
  obtain ⟨Θ, hΘ, hΘ'⟩ : ∃ Θ : Finset Z, heights len hgt T E ⊆ Θ ∧ ∀ v, θ v ∈ Θ :=
    ⟨heights len hgt T E ∪ Finset.univ.image θ, Finset.subset_union_left, fun v =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ∑ i ∈ T, (len i : ℝ) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hΘ0 : (0:ℝ) ≤ Θ.card := Nat.cast_nonneg _
  -- the errors of the numbers of the roots on the two scales
  obtain ⟨δf, B, hδf, hδB, hB⟩ := exists_err T E hδ
  have hB0 : 0 < B := by
    by_contra h1
    nlinarith only [h1, hδf, hδB, hδ, mul_nonneg hδf.le (neg_nonneg.2 (not_lt.1 h1))]
  obtain ⟨δ₁, hδ₁, hδ₁', hδ₁''⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ Θ.card * (δ₁ * (1 + Λ)) ≤ δf/2 := by
    have a0 : 0 < 2 * ((Θ.card : ℝ) + 1) * (1 + Λ) := by positivity
    refine ⟨min δ (δf / (2 * (Θ.card + 1) * (1 + Λ))), lt_min hδ (div_pos hδf a0), min_le_left _ _, ?_⟩
    have a1 : min δ (δf / (2 * (Θ.card + 1) * (1 + Λ))) * (2 * (Θ.card + 1) * (1 + Λ)) ≤ δf :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) a0.le).trans (div_mul_cancel₀ _ a0.ne').le
    have a2 : 0 < min δ (δf / (2 * (Θ.card + 1) * (1 + Λ))) := lt_min hδ (div_pos hδf a0)
    generalize min δ (δf / (2 * (Θ.card + 1) * (1 + Λ))) = d at a1 a2 ⊢
    nlinarith only [a1, a2, hΛ0, hΘ0, mul_nonneg a2.le hΛ0]
  obtain ⟨δ₂, hδ₂, hδ₂B, hδ₂'⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ * (4 * B) = δ₁ ∧ δ₂ ≤ δf := by
    refine ⟨δ₁ / (4 * B), by positivity, div_mul_cancel₀ _ (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity), hδB]
    exact hδ₁'
  -- the lengths
  obtain ⟨s, hs, hU⟩ := inner_interval (hgt := hgt) hC hD hJ0 hδ₂
  obtain ⟨r₀, hr₀, ht⟩ := lines_total hR (hC.opn (x₁ + s) (x₂ - s)) (isClosed_closure (s := φ '' Ioo x₁ x₂))
    (heights len hgt T E) hδ₂
  obtain ⟨r₂, hr₂, ht'⟩ := lines_total hR isOpen_empty (isClosed_closure (s := φ '' Ioo x₁ x₂)) Θ hδ₁
  obtain ⟨y₁, hy₁, hsep⟩ := hC.sep Θ
  obtain ⟨y₀, hy₀, -, hloc⟩ := hC.loc
  obtain ⟨y₂, ⟨g1, g2, g2', g3, g4⟩, hy₂⟩ := (((ev_small (half_pos hy₁)).and ((ev_small (half_pos hr₀)).and
    ((ev_small (half_pos hr₂)).and ((ev_small (show 0 < τ/4 by linarith)).and (ev_small hy₀))))).and self_mem_nhdsWithin).exists
  have hy₂ : 0 < y₂ := hy₂
  obtain ⟨ε, ⟨g5, g6, g7, g8⟩, hε⟩ := (((ev_small (show 0 < s/4 by linarith)).and ((ev_small hy₂).and
    ((ev_small (show 0 < τ/8 by linarith)).and (ev_small (show 0 < δf / (2 * (8 * M' + 1)) by positivity))))).and
      self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  rw [le_div_iff₀ (by positivity)] at g8
  obtain ⟨r₁, hr₁⟩ := (hc.2 (γ/2) (by linarith) (by linarith) ε hε).exists
  change ∀ᶠ a : Σ L, Ω L in likely P, ∃ S : Strings len X (n a.1 a.2),
    OnPiece lam len hgt ρ T (φ '' Ioo x₁ x₂) (q * a.1) (w a.1 a.2) (Real.exp (-(c₂/2) * a.1)) δ S ∧
      (∀ s, ∃ x ∈ Ioo x₁ x₂, S.c s = φ x ∧ Pos (Ψ (S.t s) a) x) ∧ Sep S
  filter_upwards [(hr₁ η₀ hη₀).1 (2 * (3 / b₀)), (hr₁ η₀ hη₀).2 s₀ c₂ hc₂ (by linarith), hPh, hMod, hLoc, hp, hF, ht y₂ hy₂,
    ht' 1 one_pos, two_likely (P := P) hh hγ hc₂ hM1 hq (k := s₀) (b₀ := b₀) (by linarith) hε₀ hτ hs hε] with a
      ⟨S₀, _, u0, u1, u2, _, u4⟩ u3 hPh hMod hLoc hp ⟨F, hF⟩ ht ht' ⟨⟨e1, e2⟩, e3, e4, e5, e6, e7, e8, e9⟩
  have hqL : (a.1 : ℝ) ≤ ((q * a.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hq
  have hN1 : 1 ≤ ((q * a.1 : ℕ) : ℝ) := e9.trans hqL
  have hN0 : 0 < ((q * a.1 : ℕ) : ℝ) := by linarith only [hN1]
  have b5 : 1 ≤ 2 * π * ((q * a.1 : ℕ) : ℝ) := by nlinarith only [hN1, Real.pi_gt_three]
  have hx0 := Real.exp_pos (-(γ/2 * (a.1:ℝ)))
  have he0 : 0 ≤ 3 * Real.exp (-(γ/2 * (a.1:ℝ))) / b₀ := by positivity
  have he2 : 2 * (3 * Real.exp (-(γ/2 * (a.1:ℝ))) / b₀) = 2 * (3 / b₀) * Real.exp (-(γ/2 * (a.1:ℝ))) := by ring
  have key := cells_two (T := T) (E := E) (Θ := Θ) (Ψ := fun i => Ψ i a) (N := q * a.1) (M := M')
    (e := 3 * Real.exp (-(γ/2 * a.1)) / b₀) (η := Real.exp (-(c₂/2) * a.1)) (d := 4 * s₀ * Real.exp (-(c₂ * a.1)))
    (E₀ := 3 * Real.exp (-(γ/2 * a.1))) (𝒢 := 𝒢 a (Real.exp (-((γ/2 - 2 * s₀ * c₂) * a.1))) η₀)
    (Φ := fun i c => ∃ x ∈ Ioo x₁ x₂, c = φ x ∧ Pos (Ψ i a) x) hC ha₁ h12 ha₂ (hφ.mono (Ioo_subset_Ioo ha₁ ha₂))
    (fun ζ hζ => hloc ζ (hζ.trans_le g4)) hsep hΘ hΘ' hε (by linarith only [g5]) e6 g6 (by linarith only [g1])
    (by linarith only [g2]) (by linarith only [g2']) (by linarith only [g3]) (by linarith only [g7]) (by positivity)
    (second_le hb (Nat.cast_nonneg _) (by linarith only [hc₂', hc₃, hγ]) e3) hD hT hE hJ0 hN0 hB hδ₂ hδ₂B hU ht
    (fun θ₁ hθ₁ R hR => (ht' θ₁ hθ₁ R (by rintro i ⟨_, ⟨h1, -⟩, -⟩; exact absurd h1 (notMem_empty _)) hR).2)
    S₀ (Real.exp_pos _) (fun D hDc hDs hDf => hLoc _ (Real.exp_pos _).le e4 D hDc hDs fun z hz =>
      u0 z (hDs (hDc.isClosed.frontier_subset hz)) (hDf z hz)) u1 u2 hσ
    (fun z hz => ⟨by linarith only [u4 z hz, e7, he0, he2], by linarith only [u4 z hz, e8, he2]⟩) hp hF
    (fun z₀ g1 g2 => ?_) (fun D g1 g2 g3 => hLoc _ (Real.exp_pos _).le e5 D g1 g2 g3) hb hM0.le
    (fun i hi => (hPh i hi).mono (fun z hz => ⟨⟨by linarith only [hz.1.1, ha₁], by linarith only [hz.1.2, ha₂]⟩, hz.2⟩) le_rfl
      hM')
    (fun i hi x hx => (hMod i hi x ⟨by linarith only [hx.1, ha₁], by linarith only [hx.2, ha₂]⟩).trans
      (le_mul_of_one_le_left (by positivity) b5)) le_rfl e1 e2 fun i _ x hx hP => ⟨x, hx, rfl, hP⟩
  · obtain ⟨𝒟, 𝔐, m, C⟩ := key
    obtain ⟨S, s1, s2, s3, s4, s5⟩ := C.strings fun i hi => (hT i).1 hi
    refine ⟨S, ⟨s1, s2, fun i hi => ?_⟩, s3, s4⟩
    refine count_err hD (hE i hi) ((hT i).1 hi) hi hJ0 C hN0 (hU.trans hδ₂') (fun θ hθ R h1 h2 => ?_) (hB i hi) hδf hδB
      ((s5 i hi).trans ?_)
    · obtain ⟨z1, z2⟩ := ht θ hθ R h1 h2
      exact ⟨by linarith only [z1, hδ₂'], by linarith only [z2, hδ₂']⟩
    · rw [← hΛ]
      have c1 : ε * (a.1 : ℝ) ≤ ε * ((q * a.1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hqL hε.le
      have c2 := mul_le_mul_of_nonneg_right g8 hN0.le
      have c3 := mul_le_mul_of_nonneg_right hδ₁'' hN0.le
      calc _ ≤ 8 * ((q * a.1 : ℕ) : ℝ) * M' * ε + ε * ((q * a.1 : ℕ) : ℝ) +
            Θ.card * (δ₁ * (1 + Λ) * ((q * a.1 : ℕ) : ℝ)) := by linarith only [c1]
        _ = (ε * (2 * (8 * M' + 1)) * ((q * a.1 : ℕ) : ℝ)) / 2 + Θ.card * (δ₁ * (1 + Λ)) * ((q * a.1 : ℕ) : ℝ) := by ring
        _ ≤ δf * ((q * a.1 : ℕ) : ℝ) := by linarith only [c2, c3]
  · obtain ⟨ρ', w1, _, _, w4, w5, w6⟩ := u3 S₀ z₀ g1 (hs₀ ▸ g2)
    exact ⟨ρ', fun k => (Real.exp_pos _).trans_le (w1 k).1, w4, w5, w6⟩
end Prob

#print axioms sub_sum
#print axioms piece_sub
#print axioms two_likely
#print axioms exp_of_contours
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
