import Bridge.SixRefine

/-!
Theorem 6.1 for a finite table: the cells of the second scale at one sample (13b_precision.tex:329-353).

* `second_comps`: the components of the small discs in a component of the first scale;
* `replace_family`: some members of a disjoint family of sets are replaced by disjoint families of subsets;
* `bad_le`: the number of the sets with a deficit;
* `cells_two`: let T contain all types.  The components of the first scale that are marked, or that contain a root outside the
  strings at one of the heights θ, are given up.  Every other one contains at most |V| Σ_i len i + |T| of the points, and is
  replaced by the components of the second scale.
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

/-! ### Families of sets -/

/-- **The components of the second scale** in the component of z₀. -/
theorem second_comps {κ' : Type*} [Fintype κ'] {p : κ' → ℂ} {L m₀ δ₀ r₁ d : ℝ} (S : Discs p L m₀ δ₀ r₁) {z₀ : ℂ} {ρ' : κ' → ℝ}
    (h0 : ∀ k, 0 < ρ' k) (h1 : S.small z₀ ρ' ⊆ connectedComponentIn S.E z₀)
    (h2 : ∀ z, diam (connectedComponentIn (S.small z₀ ρ') z) ≤ d) :
    ∃ 𝒩 : Finset (Set ℂ), (∀ D ∈ 𝒩, D ⊆ connectedComponentIn S.E z₀ ∧ IsCompact D ∧ diam D ≤ d ∧
        ∀ z ∈ frontier D, z ∈ connectedComponentIn S.E z₀ \ interior (S.small z₀ ρ')) ∧
      (∀ D ∈ 𝒩, ∀ D' ∈ 𝒩, D ≠ D' → Disjoint D D') ∧ ∀ z ∈ range p, z ∈ connectedComponentIn S.E z₀ → ∃ D ∈ 𝒩, z ∈ D := by
  classical
  have hsm : IsClosed (S.small z₀ ρ') := isClosed_biUnion_finset fun _ _ => isClosed_closedBall
  have hsb : Bornology.IsBounded (S.small z₀ ρ') := (Bornology.isBounded_biUnion_finset _).2 fun _ _ => isBounded_closedBall
  refine ⟨(S.inC z₀).image fun k => connectedComponentIn (S.small z₀ ρ') (p k), fun D hD => ?_, fun D hD D' hD' hne => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hD
    have e1 := comp_compact hsm hsb (p k)
    have e2 := (connectedComponentIn_subset (S.small z₀ ρ') (p k)).trans h1
    exact ⟨e2, e1, h2 _, fun z hz => ⟨e2 (e1.isClosed.frontier_subset hz), comp_off hsm hz⟩⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hD'
    by_contra h3
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h3
    exact hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  · rintro _ ⟨k, rfl⟩ hk
    have hk' : k ∈ S.inC z₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
    exact ⟨_, Finset.mem_image_of_mem _ hk', mem_connectedComponentIn (mem_iUnion₂.2 ⟨k, hk', mem_closedBall_self (h0 k).le⟩)⟩

/-- Every member of a disjoint family outside 𝔅 is replaced by a disjoint family of subsets that contains the same points of
A. -/
theorem replace_family {𝒟 𝔅 : Finset (Set ℂ)} (h𝔅 : 𝔅 ⊆ 𝒟) (hdis : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → Disjoint D D') {A : Set ℂ}
    {Pr : Set ℂ → Prop} (h : ∀ D ∈ 𝒟, D ∉ 𝔅 → ∃ 𝒩 : Finset (Set ℂ), (∀ D' ∈ 𝒩, D' ⊆ D ∧ Pr D') ∧
      (∀ D' ∈ 𝒩, ∀ D'' ∈ 𝒩, D' ≠ D'' → Disjoint D' D'') ∧ ∀ z ∈ A, z ∈ D → ∃ D' ∈ 𝒩, z ∈ D') :
    ∃ 𝒟' : Finset (Set ℂ), (∀ D' ∈ 𝒟', D' ∈ 𝔅 ∨ (∃ D ∈ 𝒟, D' ⊆ D) ∧ Pr D') ∧
      (∀ D ∈ 𝒟', ∀ D' ∈ 𝒟', D ≠ D' → Disjoint D D') ∧ ∀ z ∈ A, (∃ D ∈ 𝒟, z ∈ D) → ∃ D' ∈ 𝒟', z ∈ D' := by
  classical
  have h' : ∀ D, ∃ 𝒩 : Finset (Set ℂ), D ∈ 𝒟 → D ∉ 𝔅 → (∀ D' ∈ 𝒩, D' ⊆ D ∧ Pr D') ∧
      (∀ D' ∈ 𝒩, ∀ D'' ∈ 𝒩, D' ≠ D'' → Disjoint D' D'') ∧ ∀ z ∈ A, z ∈ D → ∃ D' ∈ 𝒩, z ∈ D' := fun D => by
    by_cases h1 : D ∈ 𝒟 ∧ D ∉ 𝔅
    · obtain ⟨𝒩, h2⟩ := h D h1.1 h1.2
      exact ⟨𝒩, fun _ _ => h2⟩
    · exact ⟨∅, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose 𝒩 h𝒩 using h'
  have hmem : ∀ D', D' ∈ 𝔅 ∪ (𝒟 \ 𝔅).biUnion 𝒩 ↔ D' ∈ 𝔅 ∨ ∃ D, (D ∈ 𝒟 ∧ D ∉ 𝔅) ∧ D' ∈ 𝒩 D := fun D' => by
    rw [Finset.mem_union, Finset.mem_biUnion]
    simp only [Finset.mem_sdiff]
  refine ⟨𝔅 ∪ (𝒟 \ 𝔅).biUnion 𝒩, fun D' hD' => ?_, fun D₁ hD₁ D₂ hD₂ hne => ?_, fun z hz ⟨D, hD, hzD⟩ => ?_⟩
  · rcases (hmem D').1 hD' with h1 | ⟨D, ⟨h1, h2⟩, h3⟩
    · exact .inl h1
    · exact .inr ⟨⟨D, h1, ((h𝒩 D h1 h2).1 D' h3).1⟩, ((h𝒩 D h1 h2).1 D' h3).2⟩
  · rcases (hmem D₁).1 hD₁ with h1 | ⟨D, ⟨h1, h2⟩, h3⟩ <;> rcases (hmem D₂).1 hD₂ with g1 | ⟨D', ⟨g1, g2⟩, g3⟩
    · exact hdis _ (h𝔅 h1) _ (h𝔅 g1) hne
    · exact (hdis _ (h𝔅 h1) _ g1 fun e => g2 (e ▸ h1)).mono_right ((h𝒩 D' g1 g2).1 D₂ g3).1
    · exact (hdis _ h1 _ (h𝔅 g1) fun e => h2 (e ▸ g1)).mono_left ((h𝒩 D h1 h2).1 D₁ h3).1
    · by_cases e : D = D'
      · subst e
        exact (h𝒩 D h1 h2).2.1 _ h3 _ g3 hne
      · exact (hdis _ h1 _ g1 e).mono ((h𝒩 D h1 h2).1 D₁ h3).1 ((h𝒩 D' g1 g2).1 D₂ g3).1
  · by_cases h1 : D ∈ 𝔅
    · exact ⟨D, (hmem D).2 (.inl h1), hzD⟩
    · obtain ⟨D', h2, h3⟩ := (h𝒩 D hD h1).2.2 z hz hzD
      exact ⟨D', (hmem D').2 (.inr ⟨D, ⟨hD, h1⟩, h2⟩), h3⟩

/-- The number of the sets with a deficit at one of the heights. -/
theorem bad_le {Z : Type*} {𝒟 𝒟' : Finset (Set ℂ)} {Θ : Finset Z} {g : Set ℂ → Z → ℝ} {A : ℝ} (hs : 𝒟' ⊆ 𝒟)
    (h0 : ∀ D ∈ 𝒟, ∀ θ ∈ Θ, 0 ≤ g D θ) (h1 : ∀ D ∈ 𝒟', ∃ θ ∈ Θ, 1 ≤ g D θ) (h2 : ∀ θ ∈ Θ, ∑ D ∈ 𝒟, g D θ ≤ A) :
    (𝒟'.card : ℝ) ≤ Θ.card * A := by
  calc (𝒟'.card : ℝ) = ∑ _D ∈ 𝒟', (1:ℝ) := by simp
    _ ≤ ∑ D ∈ 𝒟', ∑ θ ∈ Θ, g D θ := Finset.sum_le_sum fun D hD => by
        obtain ⟨θ, hθ, h3⟩ := h1 D hD
        exact h3.trans (Finset.single_le_sum (f := fun θ => g D θ) (fun θ' h4 => h0 D (hs hD) θ' h4) hθ)
    _ ≤ ∑ D ∈ 𝒟, ∑ θ ∈ Θ, g D θ := Finset.sum_le_sum_of_subset_of_nonneg hs fun D hD _ =>
        Finset.sum_nonneg fun θ hθ => h0 D hD θ hθ
    _ = ∑ θ ∈ Θ, ∑ D ∈ 𝒟, g D θ := Finset.sum_comm
    _ ≤ ∑ _θ ∈ Θ, A := Finset.sum_le_sum h2
    _ = Θ.card * A := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### The cells of the second scale -/

section Two
variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {φ : ℝ → X} {ψ : ℝ → Z} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {T : Finset ι} {E : ι → Finset Z}
  {n N : ℕ} {w : Fin n → Option (X × Z)} {Ψ : ι → ℂ → ℂ} {𝕍 κ' : Type*} [Fintype 𝕍] [Fintype κ'] {θ : 𝕍 → Z} {Θ : Finset Z}

set_option maxHeartbeats 800000 in
/-- **The cells of the second scale at one sample** (13b_precision.tex:329-353).  Let T be the set of all types, and let the discs
S₀ of the first scale be given on a rectangle that contains (x₁,x₂), with the numbers of the roots near each height θ₁ ∈ Θ (`ht`,
`ht'`: the bounds of `lines_total`).  A component without dilations and with at most |V| Σ_i len i + |T| of the points has
components of the second scale (`hsc`) with diameters at most d, and the conclusions of Lemma B.1 hold for all sets with frontiers
outside the discs of the first scale (`c1`) and for the components of the second scale (`hLoc`).  Then there are cells with the
deviation η ≥ d + e, and the cells that are given up contain at most (8NMε + εL) + |Θ| δ₁ (1 + Σ_i len i) N strings of each
type. -/
theorem cells_two (hC : Coord φ ψ) {a₁ a₂ x₁ x₂ s y₁ y₂ r₀ r₂ τ ε e η d : ℝ} (ha₁ : a₁ ≤ x₁) (h12 : x₁ ≤ x₂) (ha₂ : x₂ ≤ a₂)
    (hφ : InjOn φ (Ioo x₁ x₂)) (hr : ∀ ζ : Z, ‖ζ‖ < y₂ → ∃ y : ℝ, |y| ≤ ‖ζ‖ ∧ ψ y = ζ)
    (hsep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y y' : ℝ, |y| ≤ y₁ → |y'| ≤ y₁ → ψ y + θ₁ = ψ y' + θ₂ → θ₁ = θ₂ ∧ y = y')
    (hΘ : heights len hgt T E ⊆ Θ) (hΘ' : ∀ v, θ v ∈ Θ)
    (hε : 0 < ε) (hεs : 4 * ε ≤ s) (hηs : 4 * η ≤ s) (hεy : ε ≤ y₂) (hy₁ : 2 * y₂ ≤ y₁) (hyr : 2 * y₂ ≤ r₀)
    (hyr₂ : 2 * y₂ ≤ r₂) (hyτ : 4 * y₂ ≤ τ) (hετ : 8 * ε ≤ τ) (hd : 0 ≤ d) (hdη : d + e ≤ η)
    -- the types and their densities
    (hD : Dn lam len ρ) [IsFiniteMeasure (strP lam len hgt ρ)] (hT : ∀ i, i ∈ T ↔ 1 ≤ len i)
    (hE : ∀ i ∈ T, ∀ i', (mult len hgt i' {hgt i (len i)} : ℤ) - ∑ θ ∈ E i, (mult len hgt i' {θ} : ℤ) =
      open Classical in if i' = i then 1 else 0) (hJ0 : lam (frontier (φ '' Ioo x₁ x₂)) = 0) (hN : (0:ℝ) < N)
    {δ₁ δ' B : ℝ} (hB : ∀ i ∈ T, 1 + ((E i).card : ℝ) ≤ B) (hδ : 0 < δ') (hδB : δ' * (4 * B) = δ₁)
    (hU : (strP lam len hgt ρ).real ((closure (φ '' Ioo x₁ x₂) \ φ '' Ioo (x₁ + s) (x₂ - s)) ×ˢ univ) ≤ δ')
    (ht : ∀ θ ∈ heights len hgt T E, ∀ R : Set (Fin n), {i | ∃ q ∈ (φ '' Ioo (x₁ + s) (x₂ - s)) ×ˢ ball θ y₂, w i = some q} ⊆ R →
      R ⊆ {i | ∃ q ∈ closure (φ '' Ioo x₁ x₂) ×ˢ closedBall θ r₀, w i = some q} →
        (strP lam len hgt ρ).real ((φ '' Ioo (x₁ + s) (x₂ - s)) ×ˢ {θ}) - δ' ≤ (R.ncard : ℝ) / N ∧
          (R.ncard : ℝ) / N ≤ (strP lam len hgt ρ).real (closure (φ '' Ioo x₁ x₂) ×ˢ {θ}) + δ')
    (ht' : ∀ θ ∈ Θ, ∀ R : Set (Fin n), R ⊆ {i | ∃ q ∈ closure (φ '' Ioo x₁ x₂) ×ˢ closedBall θ r₂, w i = some q} →
      (R.ncard : ℝ) / N ≤ (strP lam len hgt ρ).real (closure (φ '' Ioo x₁ x₂) ×ˢ {θ}) + δ₁)
    -- the first scale
    {p : κ' → ℂ} {F : κ' → (𝕍 × Fin n) ⊕ ι} {L m₀ δ₀ r₁ : ℝ} (S₀ : Discs p L m₀ δ₀ r₁) (hδ₀ : 0 < δ₀)
    (c1 : ∀ D, IsCompact D → D ⊆ CRect a₁ a₂ 0 τ → (∀ z ∈ frontier D, z ∉ interior S₀.E) → ∃ m, Loc φ ψ len hgt T E w Ψ D m)
    (c2 : (S₀.marked.card : ℝ) ≤ ε * L) (c3 : ∑ D ∈ S₀.marked, diam D ≤ ε) {σ : ι → ℝ} (hσ : ∀ i, σ i * σ i = 1) {b₀ M E₀ : ℝ}
    (c4 : ∀ z, Disjoint (connectedComponentIn S₀.E z) S₀.dil →
      diam (connectedComponentIn S₀.E z) ≤ ε ∧ diam (connectedComponentIn S₀.E z) + 2 * e < 1 / (N * M))
    (c5 : ∀ θ ∈ heights len hgt T E, ∀ j, ∀ z ∈ CRect a₁ a₂ 0 τ, w j = some (φ z.re, ψ z.im + θ) → ∃ k, p k = z)
    (hF : Listed φ ψ w θ T Ψ (CRect a₁ a₂ 0 τ) p F)
    -- the second scale
    {𝒢 : ℂ → Prop} (hsc : ∀ z₀, Disjoint (connectedComponentIn S₀.E z₀) S₀.dil →
      (S₀.inC z₀).card ≤ Fintype.card 𝕍 * ∑ i ∈ T, len i + T.card →
      ∃ ρ' : κ' → ℝ, (∀ i, 0 < ρ' i) ∧ S₀.small z₀ ρ' ⊆ connectedComponentIn S₀.E z₀ ∧
        (∀ z, diam (connectedComponentIn (S₀.small z₀ ρ') z) ≤ d) ∧
        ∀ u ∈ CRect a₁ a₂ 0 τ, u ∈ connectedComponentIn S₀.E z₀ \ interior (S₀.small z₀ ρ') → 𝒢 u)
    (hLoc : ∀ D, IsCompact D → D ⊆ CRect a₁ a₂ 0 τ → (∀ z ∈ frontier D, 𝒢 z) → ∃ m, Loc φ ψ len hgt T E w Ψ D m)
    -- the phases
    (hb : 0 < b₀) (hM : 0 ≤ M) (hPh : ∀ i ∈ T, PhaseOn (Rect x₁ x₂ 0 τ) (σ i) N b₀ M (Ψ i))
    (hMod : ∀ i ∈ T, ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), |Real.log ‖Ψ i x‖| ≤ 2 * π * N * E₀) (hE0 : E₀ / b₀ ≤ e)
    (hE1 : E₀ / b₀ < τ) (hE2 : M * E₀ / b₀^2 < τ)
    {Φ : ι → X → Prop} (hΦ : ∀ i ∈ T, ∀ x ∈ Ioo x₁ x₂, Pos (Ψ i) x → Φ i (φ x)) :
    ∃ (𝒟 𝔐 : Finset (Set ℂ)) (m : Set ℂ → ι → ℕ), Cells len hgt T E (φ '' Ioo (x₁ + s) (x₂ - s)) (φ '' Ioo x₁ x₂) w y₂ r₀ η
      (8 * N * M * ε + ε * L + Θ.card * (δ₁ * (1 + ∑ i ∈ T, (len i : ℝ)) * N)) Φ 𝒟 𝔐 (rootsOver φ ψ w) m := by
  classical
  have hτ : 0 < τ := by linarith
  have hy₂ : 0 < y₂ := by linarith
  have hsubR : Rect x₁ x₂ 0 τ ⊆ CRect a₁ a₂ 0 τ := fun z hz => Inv.Rect_sub _ _ _ _
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hm : ∀ D : Set ℂ, ∃ m : ι → ℕ, (∃ m, Loc φ ψ len hgt T E w Ψ D m) → Loc φ ψ len hgt T E w Ψ D m := fun D => by
    by_cases h : ∃ m, Loc φ ψ len hgt T E w Ψ D m
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hm
  -- the first scale
  have hdε : ∀ z, diam (connectedComponentIn S₀.E z) ≤ ε := fun z => by
    by_cases h1 : connectedComponentIn S₀.E z ∈ S₀.marked
    · exact (Finset.single_le_sum (f := fun D : Set ℂ => diam D) (fun _ _ => diam_nonneg) h1).trans c3
    · rw [S₀.mem_marked hδ₀, not_not] at h1
      exact (c4 z h1).1
  obtain ⟨𝒟, d1, d2, d3, d4⟩ := comps_of_discs (x₁ := x₁) (x₂ := x₂) (s := s) (y₂ := y₂) S₀ hδ₀ hdε
  have hsub : ∀ D ∈ 𝒟, D ⊆ Rect x₁ x₂ 0 τ := fun D h u hu => by
    obtain ⟨a1, a2, a3⟩ := (d2 D h).2 u hu
    exact ⟨⟨by linarith, by linarith⟩, by rw [add_zero]; linarith⟩
  have hloc : ∀ D ∈ 𝒟, Loc φ ψ len hgt T E w Ψ D (m D) := fun D h =>
    hm D (c1 D (d2 D h).1 ((hsub D h).trans hsubR) fun z hz => by
      obtain ⟨k, rfl⟩ := d1 D h
      exact comp_off S₀.isClosed_E hz)
  have hcov : ∀ θ ∈ heights len hgt T E, ∀ j, ∀ z : ℂ, z.re ∈ Ioo (x₁ + s) (x₂ - s) → |z.im| < y₂ →
      w j = some (φ z.re, ψ z.im + θ) → z ∈ range p := fun θ hθ j z h1 h2 hj =>
    c5 θ hθ j z (hsubR ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by rw [add_zero]; linarith⟩) hj
  have hsep' : ∀ θ ∈ heights len hgt T E, ∀ θ' ∈ heights len hgt T E, ∀ y y' : ℝ, |y| ≤ y₁ → |y'| ≤ y₁ →
      ψ y + θ = ψ y' + θ' → θ = θ' ∧ y = y' := fun θ₁ h1 θ₂ h2 => hsep θ₁ (hΘ h1) θ₂ (hΘ h2)
  have hlow : ∀ i ∈ T, |(∑ D ∈ 𝒟, (m D i : ℝ)) / N - ∫ x in φ '' Ioo x₁ x₂, ρ i x ∂lam| ≤ δ₁ := fun i hi => by
    have C₁ : Cells len hgt T E (φ '' Ioo (x₁ + s) (x₂ - s)) (φ '' Ioo x₁ x₂) w y₂ r₀ 0 (∑ i ∈ T, ∑ D ∈ 𝒟, (m D i : ℝ))
        (fun _ _ => True) 𝒟 𝒟 (rootsOver φ ψ w) m :=
      cells_in_box hC h12 hφ hr hsep' hε hεs (by linarith) hεy hy₁ hyr hyτ d2 d3 (fun θ hθ j z h1 h2 hj => by
        obtain ⟨k, rfl⟩ := hcov θ hθ j z h1 h2 hj
        exact d4 k h1 h2) hloc
        (fun i hi => Finset.single_le_sum (f := fun i => ∑ D ∈ 𝒟, (m D i : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hi)
        (fun D h h' => absurd h h') hσ hN hb hPh hMod hE0 hE1 hE2 fun _ _ _ _ _ => trivial
    exact count_err hD (hE i hi) ((hT i).1 hi) hi hJ0 C₁ hN hU ht (hB i hi) hδ hδB (by rw [sub_self, abs_zero]; positivity)
  -- the deficits
  have hdef : ∀ θ₁ ∈ Θ, ∑ D ∈ 𝒟, (((rootsOver φ ψ w D θ₁).ncard : ℝ) - ∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * m D i) ≤
      δ₁ * (1 + ∑ i ∈ T, (len i : ℝ)) * N := fun θ₁ hθ₁ => by
    refine deficit_sum hD (fun i => (hT i).2) hJ0 (fun D hD D' hD' hne => disjoint_left.2 ?_) hN (ht' θ₁ hθ₁ _ ?_) hlow
    · rintro j ⟨u, hu, hj⟩ ⟨u', hu', hj'⟩
      have a1 := Option.some_injective _ (hj.symm.trans hj')
      rw [Prod.mk.injEq] at a1
      obtain ⟨b1, b2, b3⟩ := (d2 D hD).2 u hu
      obtain ⟨b1', b2', b3'⟩ := (d2 D' hD').2 u' hu'
      have a2 := hφ (show u.re ∈ Ioo x₁ x₂ from ⟨by linarith, by linarith⟩)
        (show u'.re ∈ Ioo x₁ x₂ from ⟨by linarith, by linarith⟩) a1.1
      have a3 := (hsep θ₁ hθ₁ θ₁ hθ₁ _ _ (by linarith) (by linarith) a1.2).2
      exact disjoint_left.1 (d3 D hD D' hD' hne) hu (Complex.ext a2 a3 ▸ hu')
    · refine iUnion₂_subset fun D hD j ⟨u, hu, hj⟩ => ?_
      obtain ⟨b1, b2, b3⟩ := (d2 D hD).2 u hu
      refine ⟨_, ⟨subset_closure (mem_image_of_mem φ (show u.re ∈ Ioo x₁ x₂ from ⟨by linarith, by linarith⟩)), ?_⟩, hj⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact (hC.normZ _).trans (by linarith)
  have hdef0 : ∀ D ∈ 𝒟, ∀ θ₁, ∑ i ∈ T, mult len hgt i {θ₁} * m D i ≤ (rootsOver φ ψ w D θ₁).ncard := fun D h θ₁ =>
    (hloc D h).le_card θ₁
  -- the unmarked components have at most one zero of each function
  have he0 : e ≤ η := by linarith
  have hone : ∀ D ∈ 𝒟, D ∉ S₀.marked → (∀ i ∈ T, {z | z ∈ D ∧ 1 + Ψ i z = 0}.Subsingleton) ∧ ∀ i ∈ T, m D i ≤ 1 :=
    fun D h h' => by
      have hsz : diam D + 2 * e < 1 / (N * M) := by
        obtain ⟨k, rfl⟩ := d1 D h
        rw [S₀.mem_marked hδ₀, not_not] at h'
        exact (c4 _ h').2
      have a1 : ∀ i ∈ T, {z | z ∈ D ∧ 1 + Ψ i z = 0}.Subsingleton := fun i hi => by
        obtain ⟨g1, -, f, g2, g3⟩ := zeros_positions h12 hτ (hσ i) hN hb (hPh i hi) (hMod i hi) hE1 hE2
        have g4 : ∀ z ∈ D, z.re ∈ Icc x₁ x₂ := fun z hz => by
          obtain ⟨b1, b2, -⟩ := (d2 D h).2 z hz
          exact ⟨by linarith, by linarith⟩
        have g5 : ∀ z ∈ D, 1 + Ψ i z = 0 → Pos (Ψ i) (f z) ∧ dist z (f z : ℂ) ≤ e := fun z hz h0 =>
          ⟨(g2 z (hsub D h hz) (g4 z hz) h0).2.1, (g2 z (hsub D h hz) (g4 z hz) h0).2.2.trans hE0⟩
        have g6 : ∀ z ∈ D, 1 + Ψ i z = 0 → f z ∈ Icc x₁ x₂ := fun z hz h0 => by
          obtain ⟨b1, b2, -⟩ := (d2 D h).2 z hz
          have b3 := abs_le.1 ((re_le z (f z)).trans (g5 z hz h0).2)
          exact ⟨by linarith, by linarith⟩
        have g7 : InjOn f {z | z ∈ D ∧ 1 + Ψ i z = 0} := by
          refine g3.mono ?_
          rintro z ⟨hz, h0⟩
          exact ⟨hsub D h hz, g4 z hz, h0⟩
        exact zeros_le_one (d2 D h).1 g5 g7
          (fun z hz z' hz' h0 h0' hne => g1 _ (g6 z hz h0) _ (g6 z' hz' h0') (g5 z hz h0).1 (g5 z' hz' h0').1 hne) hsz
      refine ⟨a1, fun i hi => ?_⟩
      obtain ⟨g1, g2⟩ := phase_simple (Rect_open _ _ _ _) hb (hPh i hi) (hsub D h)
      obtain ⟨g3, g4⟩ := count_simple (d2 D h).1 g1 g2
      have g5 := (hloc D h).le i hi
      rw [g4] at g5
      have : Finite {z | z ∈ D ∧ 1 + Ψ i z = 0} := g3
      have g6 : {z | z ∈ D ∧ 1 + Ψ i z = 0}.ncard ≤ 1 := ncard_le_one_iff_subsingleton.2 (a1 i hi)
      exact (Int.ofNat_le.1 g5).trans g6
  -- the cells that are given up
  obtain ⟨𝔅, h𝔅⟩ : ∃ 𝔅 : Finset (Set ℂ), 𝔅 = 𝒟.filter fun D => D ∈ S₀.marked ∨
      ∃ θ₁ ∈ Θ, ∑ i ∈ T, mult len hgt i {θ₁} * m D i < (rootsOver φ ψ w D θ₁).ncard := ⟨_, rfl⟩
  have h𝔅s : 𝔅 ⊆ 𝒟 := h𝔅 ▸ Finset.filter_subset _ _
  have hgood : ∀ D ∈ 𝒟, D ∉ 𝔅 → D ∉ S₀.marked ∧
      ∀ θ₁ ∈ Θ, (rootsOver φ ψ w D θ₁).ncard ≤ ∑ i ∈ T, mult len hgt i {θ₁} * m D i := fun D h h' => by
    rw [h𝔅, Finset.mem_filter, not_and, not_or] at h'
    obtain ⟨a1, a2⟩ := h' h
    push Not at a2
    exact ⟨a1, a2⟩
  -- the components of the second scale
  obtain ⟨𝒟', f1, f2, f3⟩ := replace_family (A := range p) (Pr := fun D' => IsCompact D' ∧ diam D' ≤ d ∧
      ∃ m, Loc φ ψ len hgt T E w Ψ D' m) h𝔅s d3 fun D h h' => by
    obtain ⟨a1, a2⟩ := hgood D h h'
    obtain ⟨a3, a4⟩ := hone D h a1
    obtain ⟨k, hk⟩ := d1 D h
    have a5 : (S₀.inC (p k)).card ≤ Fintype.card 𝕍 * ∑ i ∈ T, len i + T.card := by
      refine points_le hF ((hsub D h).trans hsubR) (fun v u hu u' hu' g1 g2 => ?_) (fun v => a2 _ (hΘ' v)) a4 a3 _
        fun k' hk' => hk ▸ (Finset.mem_filter.1 hk').2
      obtain ⟨b1, b2, b3⟩ := (d2 D h).2 u hu
      obtain ⟨b1', b2', b3'⟩ := (d2 D h).2 u' hu'
      exact Complex.ext (hφ (show u.re ∈ Ioo x₁ x₂ from ⟨by linarith, by linarith⟩)
        (show u'.re ∈ Ioo x₁ x₂ from ⟨by linarith, by linarith⟩) g1)
        (hsep _ (hΘ' v) _ (hΘ' v) _ _ (by linarith) (by linarith) g2).2
    subst hk
    rw [S₀.mem_marked hδ₀, not_not] at a1
    obtain ⟨ρ', b1, b2, b3, b4⟩ := hsc (p k) a1 a5
    obtain ⟨𝒩, e1, e2, e3⟩ := second_comps S₀ b1 b2 b3
    refine ⟨𝒩, fun D' hD' => ?_, e2, e3⟩
    obtain ⟨g1, g2, g3, g4⟩ := e1 D' hD'
    refine ⟨g1, g2, g3, hLoc D' g2 (g1.trans ((hsub _ h).trans hsubR)) fun z hz => ?_⟩
    exact b4 z (hsubR (hsub _ h (g1 (g2.isClosed.frontier_subset hz)))) (g4 z hz)
  refine ⟨𝒟', 𝔅, m, cells_in_box hC h12 hφ hr hsep' hε hεs hηs hεy hy₁ hyr hyτ (fun D' h => ?_) f2 (fun θ hθ j z h1 h2 hj => ?_)
    (fun D' h => ?_) (fun i hi => ?_) (fun D' h h' => ?_) hσ hN hb hPh hMod hE0 hE1 hE2 hΦ⟩
  · rcases f1 D' h with g1 | ⟨⟨D, g1, g2⟩, g3, -⟩
    · exact d2 D' (h𝔅s g1)
    · exact ⟨g3, fun u hu => (d2 D g1).2 u (g2 hu)⟩
  · obtain ⟨k, rfl⟩ := hcov θ hθ j z h1 h2 hj
    exact f3 _ (mem_range_self k) (d4 k h1 h2)
  · rcases f1 D' h with g1 | ⟨-, -, -, g4⟩
    · exact hloc D' (h𝔅s g1)
    · exact hm D' g4
  · -- the loss
    have a1 := marked_loss (Rect_open x₁ x₂ 0 τ) (hσ i) hN hb hM (hPh i hi) hε (𝒟.filter fun D => D ∈ S₀.marked)
      ((Finset.sum_le_sum_of_subset_of_nonneg (fun D h => (Finset.mem_filter.1 h).2) fun _ _ _ => diam_nonneg).trans c3)
      (fun D h => by
        have h' := (Finset.mem_filter.1 h).1
        refine ⟨(d2 D h').1, fun z hz u hu => ?_⟩
        obtain ⟨b1, b2, b3⟩ := (d2 D h').2 z hz
        rw [mem_ball, dist_eq_norm] at hu
        have b4 := abs_lt.1 ((Complex.abs_re_le_norm (u - z)).trans_lt hu)
        have b5 := abs_lt.1 ((Complex.abs_im_le_norm (u - z)).trans_lt hu)
        have b6 := abs_lt.1 b3
        rw [Complex.sub_re] at b4
        rw [Complex.sub_im] at b5
        exact ⟨⟨by linarith, by linarith⟩, by rw [add_zero, abs_lt]; constructor <;> linarith⟩)
      (m := fun D => m D i) fun D h => (hloc D (Finset.mem_filter.1 h).1).le i hi
    have a2 : ((𝒟.filter fun D => D ∈ S₀.marked).card : ℝ) ≤ S₀.marked.card := by
      exact_mod_cast Finset.card_le_card fun D h => (Finset.mem_filter.1 h).2
    have a3 : ((𝔅.filter fun D => D ∉ S₀.marked).card : ℝ) ≤ Θ.card * (δ₁ * (1 + ∑ i ∈ T, (len i : ℝ)) * N) := by
      refine bad_le (𝒟 := 𝒟) (g := fun D θ₁ => ((rootsOver φ ψ w D θ₁).ncard : ℝ) - ∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * m D i)
        ((Finset.filter_subset _ _).trans h𝔅s) (fun D h θ₁ _ => ?_) (fun D h => ?_) hdef
      · have b1 : ((∑ i ∈ T, mult len hgt i {θ₁} * m D i : ℕ) : ℝ) ≤ (rootsOver φ ψ w D θ₁).ncard := by
          exact_mod_cast hdef0 D h θ₁
        push_cast at b1
        linarith
      · obtain ⟨b1, b2⟩ := Finset.mem_filter.1 h
        rw [h𝔅, Finset.mem_filter] at b1
        obtain ⟨θ₁, b3, b4⟩ := b1.2.resolve_left b2
        refine ⟨θ₁, b3, ?_⟩
        have b5 : ((∑ i ∈ T, mult len hgt i {θ₁} * m D i : ℕ) : ℝ) + 1 ≤ (rootsOver φ ψ w D θ₁).ncard := by exact_mod_cast b4
        push_cast at b5
        linarith
    have a4 : ∑ D ∈ 𝔅, (m D i : ℝ) ≤ ∑ D ∈ 𝒟.filter (fun D => D ∈ S₀.marked), (m D i : ℝ) +
        (𝔅.filter fun D => D ∉ S₀.marked).card := by
      rw [← Finset.sum_filter_add_sum_filter_not 𝔅 fun D => D ∈ S₀.marked]
      refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h𝔅s) fun _ _ _ =>
        Nat.cast_nonneg _) ?_
      have b1 : ∀ D ∈ 𝔅.filter (fun D => D ∉ S₀.marked), (m D i : ℝ) ≤ 1 := fun D h => by
        obtain ⟨b1, b2⟩ := Finset.mem_filter.1 h
        exact_mod_cast (hone D (h𝔅s b1) b2).2 i hi
      calc _ ≤ ∑ _D ∈ 𝔅.filter (fun D => D ∉ S₀.marked), (1:ℝ) := Finset.sum_le_sum b1
        _ = _ := by simp
    linarith
  · obtain ⟨-, -, g3, -⟩ := (f1 D' h).resolve_left h'
    linarith

end Two

#print axioms second_comps
#print axioms replace_family
#print axioms bad_le
#print axioms cells_two
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
