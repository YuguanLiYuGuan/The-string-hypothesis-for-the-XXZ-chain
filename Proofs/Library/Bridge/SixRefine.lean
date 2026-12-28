import Bridge.SixPiece
import Bridge.SixGiven

/-!
Theorem 6.1 for a finite table, statements at one sample (13b_precision.tex:329-353).

* `Loc.le_card`: the strings over a compact set D use, at every height, at most as many roots as there are over D at this height;
* `deficit_sum`: if T contains all types, the number of the roots over the cells of the first scale that belong to no string is
  a small multiple of N at every height, because the strings exhaust the limiting mass of each height;
* `points_le`: a cell without such roots, with at most one string and one zero of 1 + Ψ_i for each type i, contains a number of
  points of the contours that is bounded by the table;
* `comps_of_discs`, `cells_in_box`: the components of the contours of the first scale over a rectangle, and cells from any
  compact disjoint sets in this rectangle.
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

/-! ### The roots that belong to no string -/

section Deficit
variable {X Z ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Z] {φ : ℝ → X} {ψ : ℝ → Z}
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {T : Finset ι} {E : ι → Finset Z} {n : ℕ} {w : Fin n → Option (X × Z)} {Ψ : ι → ℂ → ℂ}

/-- A type has at most len i members at the heights in O. -/
theorem mult_len (i : ι) (O : Set Z) : mult len hgt i O ≤ len i := by
  classical
  unfold mult
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]; omega

/-- The strings over D have together at most as many members at the height θ₁ as there are roots over D at this height. -/
theorem Loc.le_card {D : Set ℂ} {m : ι → ℕ} (h : Loc φ ψ len hgt T E w Ψ D m) (θ₁ : Z) :
    ∑ i ∈ T, mult len hgt i {θ₁} * m i ≤ (rootsOver φ ψ w D θ₁).ncard := by
  classical
  obtain ⟨g, hg, hg'⟩ := h.alloc
  set A : Finset (Σ i : T, Fin (m i) × Fin (len i)) := (Finset.univ : Finset T).sigma fun i =>
    (Finset.univ : Finset (Fin (m i))) ×ˢ (Finset.univ.filter fun k : Fin (len i) => hgt i (k+1) = θ₁) with hA
  have h1 : A.card = ∑ i ∈ T, mult len hgt i {θ₁} * m i := by
    rw [hA, Finset.card_sigma, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (mult len hgt i.1 {θ₁} : ℝ) = (Finset.univ.filter fun k : Fin (len i) => hgt i (k+1) = θ₁).card := by
      rw [mult_fin, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, Nat.cast_injective e1]
  rw [← h1, ← ncard_coe_finset, ← ncard_image_of_injective _ hg]
  refine ncard_le_ncard ?_ (toFinite _)
  rintro _ ⟨v, hv, rfl⟩
  have h2 : hgt v.1 (v.2.2.1 + 1) = θ₁ :=
    (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hv)).2).2).2
  exact h2 ▸ hg' v

/-- **The strings exhaust the mass of every height** (13b_precision.tex:329-333) at one sample.  Let T contain all types.  If the
numbers of the strings over the disjoint sets D ∈ 𝒟 are N∫_J ρ_i up to errors δ₁N, and the number of the roots over these sets at
the height θ₁ is at most the limiting mass of this height up to an error δ₁N, then at most δ₁(1 + Σ_i len i)N of these roots
belong to no string. -/
theorem deficit_sum [Countable ι] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] {lam : Measure X}
    [SFinite lam] {ρ : ι → X → ℝ} (hD : Dn lam len ρ) (hT : ∀ i, 1 ≤ len i → i ∈ T) {J : Set X} (hJ0 : lam (frontier J) = 0)
    {𝒟 : Finset (Set ℂ)}
    {m : Set ℂ → ι → ℕ} {θ₁ : Z} (hdis : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → Disjoint (rootsOver φ ψ w D θ₁) (rootsOver φ ψ w D' θ₁))
    {N δ₁ : ℝ} (hN : 0 < N)
    (hup : ((⋃ D ∈ 𝒟, rootsOver φ ψ w D θ₁).ncard : ℝ) / N ≤ (strP lam len hgt ρ).real (closure J ×ˢ {θ₁}) + δ₁)
    (hlow : ∀ i ∈ T, |(∑ D ∈ 𝒟, (m D i : ℝ)) / N - ∫ x in J, ρ i x ∂lam| ≤ δ₁) :
    ∑ D ∈ 𝒟, (((rootsOver φ ψ w D θ₁).ncard : ℝ) - ∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * m D i) ≤
      δ₁ * (1 + ∑ i ∈ T, (len i : ℝ)) * N := by
  have h1 : ((⋃ D ∈ 𝒟, rootsOver φ ψ w D θ₁).ncard : ℝ) = ∑ D ∈ 𝒟, ((rootsOver φ ψ w D θ₁).ncard : ℝ) := by
    have a1 := Set.Finite.ncard_biUnion 𝒟.finite_toSet (s := fun D => rootsOver φ ψ w D θ₁) (fun _ _ => toFinite _)
      fun D hD' D' hD'' hne => hdis D hD' D' hD'' hne
    rw [finsum_mem_coe_finset] at a1
    rw [← Nat.cast_sum, ← a1]
    rfl
  have h2 : (strP lam len hgt ρ).real (closure J ×ˢ {θ₁}) = ∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * ∫ x in J, ρ i x ∂lam := by
    refine (strP_rect hD isClosed_closure.measurableSet (measurableSet_singleton θ₁)).unique ?_
    have e1 : ∀ i, ∫ x in closure J, ρ i x ∂lam = ∫ x in J, ρ i x ∂lam := fun i =>
      setIntegral_congr_set (closure_ae_eq_of_null_frontier hJ0)
    simp only [e1]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    have e2 : len i = 0 := by
      by_contra h
      exact hi (hT i (Nat.pos_of_ne_zero h))
    have e3 : mult len hgt i {θ₁} = 0 := Nat.le_zero.1 (e2 ▸ mult_len i _)
    rw [e3, Nat.cast_zero, zero_mul]
  rw [h1, h2, div_le_iff₀ hN] at hup
  have h3 : ∑ D ∈ 𝒟, ∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * m D i = ∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * ∑ D ∈ 𝒟, (m D i : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h4 : ∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * ((∫ x in J, ρ i x ∂lam) * N) - δ₁ * (∑ i ∈ T, (len i : ℝ)) * N ≤
      ∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * ∑ D ∈ 𝒟, (m D i : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have e1 := (abs_le.1 (hlow i hi)).1
    have e2 : ((∫ x in J, ρ i x ∂lam) - δ₁) * N ≤ ∑ D ∈ 𝒟, (m D i : ℝ) := by
      rw [← le_div_iff₀ hN]; linarith
    have e3 : (mult len hgt i {θ₁} : ℝ) ≤ len i := by exact_mod_cast mult_len i _
    have e4 : 0 ≤ δ₁ := (abs_nonneg _).trans (hlow i hi)
    have e5 := mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) (mult len hgt i {θ₁}))
    have e6 := mul_le_mul_of_nonneg_right e3 (mul_nonneg e4 hN.le)
    nlinarith only [e5, e6]
  have h5 : (∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * ∫ x in J, ρ i x ∂lam) * N =
      ∑ i ∈ T, (mult len hgt i {θ₁} : ℝ) * ((∫ x in J, ρ i x ∂lam) * N) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_sub_distrib, h3]
  rw [add_mul, h5] at hup
  nlinarith only [hup, h4]

/-- **A bounded number of points** (13b_precision.tex:333-334): let every root over D at one of the heights θ_v belong to one of
the strings over D, let there be at most one string of each type over D, and at most one zero of each 1 + Ψ_i, i ∈ T, in D.  Then
at most |V| Σ_i len i + |T| of the points p lie in D. -/
theorem points_le {𝕍 κ' : Type*} [Fintype 𝕍] [Fintype κ'] {θ : 𝕍 → Z} {K : Set ℂ} {p : κ' → ℂ} {F : κ' → (𝕍 × Fin n) ⊕ ι}
    (hF : Listed φ ψ w θ T Ψ K p F) {D : Set ℂ} (hDK : D ⊆ K)
    (hinj : ∀ v, ∀ u ∈ D, ∀ u' ∈ D, φ u.re = φ u'.re → ψ u.im + θ v = ψ u'.im + θ v → u = u') {m : ι → ℕ}
    (hroots : ∀ v, (rootsOver φ ψ w D (θ v)).ncard ≤ ∑ i ∈ T, mult len hgt i {θ v} * m i) (hm : ∀ i ∈ T, m i ≤ 1)
    (hone : ∀ i ∈ T, {z | z ∈ D ∧ 1 + Ψ i z = 0}.Subsingleton) (s : Finset κ') (hs : ∀ k ∈ s, p k ∈ D) :
    s.card ≤ Fintype.card 𝕍 * ∑ i ∈ T, len i + T.card := by
  classical
  set R : 𝕍 → Finset (𝕍 × Fin n) := fun v =>
    (toFinite (rootsOver φ ψ w D (θ v))).toFinset.map ⟨fun j => (v, j), fun _ _ h => (Prod.mk.inj h).2⟩ with hR
  have h1 : ∀ v, (R v).card ≤ ∑ i ∈ T, len i := fun v => by
    rw [hR]
    simp only [Finset.card_map]
    rw [← ncard_eq_toFinset_card _ (toFinite _)]
    exact (hroots v).trans (Finset.sum_le_sum fun i hi => (Nat.mul_le_mul (mult_len i _) (hm i hi)).trans (mul_one _).le)
  have h2 : ((Finset.univ.biUnion R).disjSum T).card ≤ Fintype.card 𝕍 * ∑ i ∈ T, len i + T.card := by
    rw [Finset.card_disjSum]
    refine Nat.add_le_add_right (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun v _ => h1 v).trans ?_)) _
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine le_trans (Finset.card_le_card_of_injOn F (fun k hk => ?_) fun k hk k' hk' e => ?_) h2
  · have a1 := hs k hk
    rcases h : F k with ⟨v, j⟩ | i
    · exact Finset.mem_coe.2 (Finset.inl_mem_disjSum.2 (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, Finset.mem_map.2
        ⟨j, (Finite.mem_toFinset _).2 ⟨p k, a1, hF.root k (hDK a1) v j h⟩, rfl⟩⟩))
    · exact Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 (hF.zero k (hDK a1) i h).1)
  · have a1 := hs k hk
    have a2 := hs k' hk'
    refine hF.inj k k' (hDK a1) e ?_
    rcases h : F k with ⟨v, j⟩ | i
    · have b1 := hF.root k (hDK a1) v j h
      have b2 := hF.root k' (hDK a2) v j (e ▸ h)
      have b3 := Option.some_injective _ (b1.symm.trans b2)
      rw [Prod.mk.injEq] at b3
      exact hinj v _ a1 _ a2 b3.1 b3.2
    · obtain ⟨b1, b2⟩ := hF.zero k (hDK a1) i h
      exact hone i b1 ⟨a1, b2⟩ ⟨a2, (hF.zero k' (hDK a2) i (e ▸ h)).2⟩

end Deficit

/-! ### The cells over a rectangle -/

section Box
variable {X Z ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Z] {φ : ℝ → X} {ψ : ℝ → Z}
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {T : Finset ι} {E : ι → Finset Z} {n : ℕ} {w : Fin n → Option (X × Z)}

/-- **The components of the first scale over a rectangle** (13b_precision.tex:240-250, 312-325): those that contain one of
the points p and meet x₁+s < Re z < x₂-s, |Im z| < y₂.  Their diameters are at most ε. -/
theorem comps_of_discs {x₁ x₂ s y₂ ε : ℝ} {κ' : Type*} [Fintype κ'] {p : κ' → ℂ} {L m₀ δ₀ r₁ : ℝ} (S : Discs p L m₀ δ₀ r₁)
    (hδ₀ : 0 < δ₀) (hd : ∀ z, diam (connectedComponentIn S.E z) ≤ ε) :
    ∃ 𝒟 : Finset (Set ℂ), (∀ D ∈ 𝒟, ∃ k, connectedComponentIn S.E (p k) = D) ∧
      (∀ D ∈ 𝒟, IsCompact D ∧ ∀ u ∈ D, x₁ + s - ε < u.re ∧ u.re < x₂ - s + ε ∧ |u.im| < y₂ + ε) ∧
      (∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → Disjoint D D') ∧
      ∀ k, (p k).re ∈ Ioo (x₁ + s) (x₂ - s) → |(p k).im| < y₂ → ∃ D ∈ 𝒟, p k ∈ D := by
  classical
  refine ⟨(Finset.univ.image fun k => connectedComponentIn S.E (p k)).filter fun D =>
    ∃ z ∈ D, z.re ∈ Ioo (x₁ + s) (x₂ - s) ∧ |z.im| < y₂, fun D hD => ?_, fun D hD => ?_, fun D hD D' hD' hne => ?_,
    fun k h1 h2 => ?_⟩
  · obtain ⟨k, -, h⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hD).1
    exact ⟨k, h⟩
  · obtain ⟨h1, z, hz, h2, h3⟩ := Finset.mem_filter.1 hD
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
    have hc := comp_compact S.isClosed_E S.isBounded_E (p k)
    refine ⟨hc, fun u hu => ?_⟩
    have a1 := (dist_le_diam_of_mem hc.isBounded hu hz).trans (hd _)
    have a2 := abs_le.1 ((Complex.abs_re_le_norm (u - z)).trans ((dist_eq_norm u z).ge.trans a1))
    have a3 := abs_le.1 ((Complex.abs_im_le_norm (u - z)).trans ((dist_eq_norm u z).ge.trans a1))
    rw [Complex.sub_re] at a2
    rw [Complex.sub_im] at a3
    have a4 := abs_lt.1 h3
    exact ⟨by linarith [h2.1], by linarith [h2.2], abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hD).1
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hD').1
    by_contra h1
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h1
    exact hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  · have hk : p k ∈ connectedComponentIn S.E (p k) := mem_connectedComponentIn
      (.inr (mem_iUnion.2 ⟨k, mem_closedBall_self (hδ₀.le.trans (S.ρ_mem k).1)⟩))
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), p k, hk, h1, h2⟩, hk⟩

/-- **Cells from disjoint compact sets in a rectangle** at one sample: `cells_of_sets` with the positions of the zeros of 1 + Ψ_i
from the bounds of the phases.  The rectangle is x₁+s-ε < Re z < x₂-s+ε, |Im z| < y₂+ε. -/
theorem cells_in_box (hC : Coord φ ψ) {x₁ x₂ s y₁ y₂ r₀ τ ε e η κ : ℝ} (h12 : x₁ ≤ x₂) (hφ : InjOn φ (Ioo x₁ x₂))
    (hr : ∀ ζ : Z, ‖ζ‖ < y₂ → ∃ y : ℝ, |y| ≤ ‖ζ‖ ∧ ψ y = ζ)
    (hsep : ∀ θ ∈ heights len hgt T E, ∀ θ' ∈ heights len hgt T E, ∀ y y' : ℝ, |y| ≤ y₁ → |y'| ≤ y₁ →
      ψ y + θ = ψ y' + θ' → θ = θ' ∧ y = y')
    (hε : 0 < ε) (hεs : 4 * ε ≤ s) (hηs : 4 * η ≤ s) (hεy : ε ≤ y₂)
    (hy₁ : 2 * y₂ ≤ y₁) (hyr : 2 * y₂ ≤ r₀) (hyτ : 4 * y₂ ≤ τ) {Ψ : ι → ℂ → ℂ} {𝒟 𝔐 : Finset (Set ℂ)} {m : Set ℂ → ι → ℕ}
    (hbox : ∀ D ∈ 𝒟, IsCompact D ∧ ∀ u ∈ D, x₁ + s - ε < u.re ∧ u.re < x₂ - s + ε ∧ |u.im| < y₂ + ε)
    (hdis : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → Disjoint D D')
    (hcov : ∀ θ ∈ heights len hgt T E, ∀ j, ∀ z : ℂ, z.re ∈ Ioo (x₁ + s) (x₂ - s) → |z.im| < y₂ →
      w j = some (φ z.re, ψ z.im + θ) → ∃ D ∈ 𝒟, z ∈ D)
    (hloc : ∀ D ∈ 𝒟, Loc φ ψ len hgt T E w Ψ D (m D)) (hloss : ∀ i ∈ T, ∑ D ∈ 𝔐, (m D i : ℝ) ≤ κ)
    (hsize : ∀ D ∈ 𝒟, D ∉ 𝔐 → diam D + e ≤ η)
    {σ : ι → ℝ} (hσ : ∀ i, σ i * σ i = 1) {N b₀ M E₀ : ℝ} (hN : 0 < N) (hb : 0 < b₀)
    (hPh : ∀ i ∈ T, PhaseOn (Rect x₁ x₂ 0 τ) (σ i) N b₀ M (Ψ i))
    (hMod : ∀ i ∈ T, ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), |Real.log ‖Ψ i x‖| ≤ 2 * π * N * E₀) (hE : E₀ / b₀ ≤ e)
    (hE1 : E₀ / b₀ < τ) (hE2 : M * E₀ / b₀^2 < τ)
    {Φ : ι → X → Prop} (hΦ : ∀ i ∈ T, ∀ x ∈ Ioo x₁ x₂, Pos (Ψ i) x → Φ i (φ x)) :
    Cells len hgt T E (φ '' Ioo (x₁ + s) (x₂ - s)) (φ '' Ioo x₁ x₂) w y₂ r₀ η κ Φ 𝒟 𝔐 (rootsOver φ ψ w) m := by
  have hτ : 0 < τ := by linarith
  have hsub : ∀ D ∈ 𝒟, D ⊆ Rect x₁ x₂ 0 τ := fun D h u hu => by
    obtain ⟨a1, a2, a3⟩ := (hbox D h).2 u hu
    exact ⟨⟨by linarith, by linarith⟩, by rw [add_zero]; linarith⟩
  have hre : ∀ D ∈ 𝒟, ∀ u ∈ D, u.re ∈ Icc x₁ x₂ := fun D h u hu => by
    obtain ⟨a1, a2, -⟩ := (hbox D h).2 u hu
    exact ⟨by linarith, by linarith⟩
  have hf : ∀ i, ∃ f : ℂ → ℝ, i ∈ T → (∀ z ∈ Rect x₁ x₂ 0 τ, z.re ∈ Icc x₁ x₂ → 1 + Ψ i z = 0 →
      f z ∈ Ioo (x₁ - τ) (x₂ + τ) ∧ Pos (Ψ i) (f z) ∧ dist z (f z : ℂ) ≤ E₀ / b₀) ∧
      InjOn f {z | z ∈ Rect x₁ x₂ 0 τ ∧ z.re ∈ Icc x₁ x₂ ∧ 1 + Ψ i z = 0} := fun i => by
    by_cases hi : i ∈ T
    · obtain ⟨-, -, f, hf⟩ := zeros_positions h12 hτ (hσ i) hN hb (hPh i hi) (hMod i hi) hE1 hE2
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using hf
  refine cells_of_sets hC hφ hr hsep (f := f) (e := e) (fun D h => ⟨(hbox D h).1, fun u hu => ?_⟩) hdis hcov hloc hloss
    (fun D h h' => ⟨hsize D h h', fun u hu => ?_⟩)
    (fun i hi D h => phase_simple (Rect_open _ _ _ _) hb (hPh i hi) (hsub D h))
    (fun i hi => ⟨fun D h z hz h0 => ?_, (hf i hi).2.mono ?_⟩) hΦ
  · obtain ⟨a1, a2, a3⟩ := (hbox D h).2 u hu
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨a1, a2, -⟩ := (hbox D h).2 u hu
    have a3 := hsize D h h'
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨-, a1, a2⟩ := (hf i hi).1 z (hsub D h hz) (hre D h z hz) h0
    exact ⟨a1, a2.trans hE⟩
  · rintro z ⟨⟨D, h, hz⟩, h0⟩
    exact ⟨hsub D h hz, hre D h z hz, h0⟩

end Box

#print axioms Loc.le_card
#print axioms deficit_sum
#print axioms points_le
#print axioms comps_of_discs
#print axioms cells_in_box
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
