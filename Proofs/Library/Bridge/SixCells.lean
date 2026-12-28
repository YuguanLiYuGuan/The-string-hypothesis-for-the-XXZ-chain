import Mathlib.Data.Set.Card.Arithmetic
import AnnalsGibbs.ClaudeTBATruncP
import Bridge.SixGlue
import Bridge.SixAlloc

/-!
The number of the strings over one open set J of centres, 13b_precision.tex:294-327, without any reference to the contours.

At one sample let 𝒟 be a finite family of cells D, for example closed components of the common contours, with the set R D θ of the
roots over D at the height θ (`Cells`).  The cells contain all roots over a smaller open set U ⊂ J near the finitely many heights
of the types in T, and the roots over them lie over J near these heights.  Over D there are m(D,i) strings of type i ∈ T, where
|R D θ_{i,n_i}| - m(D,i) is the number of the roots over D at the height after the last member, or zero for the types of the last
row of a finite table.  From the cells D ∈ 𝔐 no strings are taken; they contain few of them.  Then the number of the strings of
type i that remain is N∫_J ρ_i up to a small multiple of N, by the weak convergence of the root measures.

Main results: `Cells.strings`, `Cells.total`, `piece_of_cells`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw

/-! ### One sample -/

section Sample
variable {X Z ι 𝔻 : Type*} [PseudoMetricSpace X] [MetricSpace Z] {len : ι → ℕ} {hgt : ι → ℕ → Z} {n : ℕ}
  {T : Finset ι} {E : ι → Finset Z}

open Classical in
/-- The heights that enter the count of the strings with types in T: the heights of their members and the heights in E i. -/
def heights (len : ι → ℕ) (hgt : ι → ℕ → Z) (T : Finset ι) (E : ι → Finset Z) : Finset Z :=
  T.biUnion fun i => (Finset.Icc 1 (len i)).image (hgt i) ∪ E i

theorem mem_heights {i : ι} (hi : i ∈ T) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ len i) : hgt i k ∈ heights len hgt T E := by
  classical
  exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩)⟩

theorem end_heights {i : ι} (hi : i ∈ T) {θ : Z} (h : θ ∈ E i) : θ ∈ heights len hgt T E := by
  classical
  exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_union_right _ h⟩

/-- Finitely many cells D ∈ 𝒟 with the roots R D θ over them and m D i strings of the types i ∈ T over each cell.
`low`: the roots over U at distance less than r from one of the heights lie over a cell; `up`: the roots over the cells lie over J
at distance at most r₀ from the height; `disj`: roots over different cells are different; `count`: the number of the strings of
type i is the number of the roots at the last height of the type minus the numbers at the heights in E i; `loss`: the cells in 𝔐
have at most κ strings of each type; `alloc`: over each other cell the strings can be formed without using a root twice; `cen`:
these strings have centres in J with the property Φ, at most η from all possible members, and different centres for strings of one
type. -/
structure Cells (len : ι → ℕ) (hgt : ι → ℕ → Z) (T : Finset ι) (E : ι → Finset Z) (U J : Set X) (w : Fin n → Option (X × Z))
    (r r₀ η κ : ℝ) (Φ : ι → X → Prop) (𝒟 𝔐 : Finset 𝔻) (R : 𝔻 → Z → Set (Fin n)) (m : 𝔻 → ι → ℕ) : Prop where
  low : ∀ θ ∈ heights len hgt T E, ∀ j, (∃ q ∈ U ×ˢ Metric.ball θ r, w j = some q) → ∃ D ∈ 𝒟, j ∈ R D θ
  up : ∀ θ ∈ heights len hgt T E, ∀ D ∈ 𝒟, ∀ j ∈ R D θ, ∃ q ∈ J ×ˢ Metric.closedBall θ r₀, w j = some q
  disj : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → ∀ θ ∈ heights len hgt T E, ∀ θ' ∈ heights len hgt T E, Disjoint (R D θ) (R D' θ')
  count : ∀ D ∈ 𝒟, ∀ i ∈ T, m D i + ∑ θ ∈ E i, (R D θ).ncard = (R D (hgt i (len i))).ncard
  loss : ∀ i ∈ T, ∑ D ∈ 𝔐, (m D i : ℝ) ≤ κ
  alloc : ∀ D ∈ 𝒟, D ∉ 𝔐 → ∃ g : (Σ i : T, Fin (m D i) × Fin (len i)) → Fin n, Injective g ∧
    ∀ v, g v ∈ R D (hgt v.1 (v.2.2.1 + 1))
  cen : ∃ c : 𝔻 → ι → ℕ → X,
    (∀ D ∈ 𝒟, D ∉ 𝔐 → ∀ i ∈ T, ∀ s < m D i, c D i s ∈ J ∧ Φ i (c D i s) ∧ ∀ k, 1 ≤ k → k ≤ len i → ∀ j ∈ R D (hgt i k),
      ∃ q, w j = some q ∧ q.1 ∈ J ∧ dist q (c D i s, hgt i k) ≤ η) ∧
    ∀ i ∈ T, ∀ D ∈ 𝒟, D ∉ 𝔐 → ∀ D' ∈ 𝒟, D' ∉ 𝔐 → ∀ s < m D i, ∀ s' < m D' i, c D i s = c D' i s' → D = D' ∧ s = s'

variable {U J : Set X} {w : Fin n → Option (X × Z)} {r r₀ η κ : ℝ} {Φ : ι → X → Prop} {𝒟 𝔐 : Finset 𝔻}
  {R : 𝔻 → Z → Set (Fin n)} {m : 𝔻 → ι → ℕ}

/-- The strings of the cells outside 𝔐 as one family. -/
theorem Cells.strings (C : Cells len hgt T E U J w r r₀ η κ Φ 𝒟 𝔐 R m) (hT : ∀ i ∈ T, 1 ≤ len i) :
    ∃ S : Strings len X n, (∀ s, S.t s ∈ T ∧ S.c s ∈ J) ∧
      (∀ s k, ∃ q, w (S.a s k) = some q ∧ q.1 ∈ J ∧ dist q (S.c s, hgt (S.t s) (k+1)) ≤ η) ∧
      (∀ s, Φ (S.t s) (S.c s)) ∧ Sep S ∧ ∀ i ∈ T, |S.sum i (fun _ => 1) - ∑ D ∈ 𝒟, (m D i : ℝ)| ≤ κ := by
  classical
  obtain ⟨c, hc, hc'⟩ := C.cen
  set A := 𝒟.filter fun D => D ∉ 𝔐 with hA
  have hA' : ∀ D : A, D.1 ∈ 𝒟 ∧ D.1 ∉ 𝔐 := fun D => Finset.mem_filter.1 D.2
  choose g hg hgR using fun D : A => C.alloc D (hA' D).1 (hA' D).2
  obtain ⟨S, h1, h2, -, h4⟩ := strings_of (len := len) (hgt := hgt) A.attach T hT (m := fun D => m D.1) (c := fun D => c D.1)
    (R := fun D => R D.1) g (fun D _ => hg D) (fun D _ => hgR D) fun D _ D' _ hne v v' e =>
      disjoint_left.1 (C.disj D (hA' D).1 D' (hA' D').1 (fun h => hne (Subtype.ext h)) _
        (mem_heights v.1.2 (Nat.le_add_left _ _) v.2.2.2) _ (mem_heights v'.1.2 (Nat.le_add_left _ _) v'.2.2.2))
        (hgR D v) (e ▸ hgR D' v')
  refine ⟨S, fun s => ?_, fun s k => ?_, fun s => ?_, fun s s' ht hs => ?_, fun i hi => ?_⟩
  · obtain ⟨D, -, a1, j, a2, a3, -⟩ := h1 s
    exact ⟨a1, a3 ▸ (hc D (hA' D).1 (hA' D).2 _ a1 j a2).1⟩
  · obtain ⟨D, -, a1, j, a2, a3, a4⟩ := h1 s
    rw [a3]
    exact (hc D (hA' D).1 (hA' D).2 _ a1 j a2).2.2 (k+1) (Nat.le_add_left _ _) k.2 _ (a4 k)
  · obtain ⟨D, -, a1, j, a2, a3, -⟩ := h1 s
    exact a3 ▸ (hc D (hA' D).1 (hA' D).2 _ a1 j a2).2.1
  · have hs1 : S.t s ∈ T := by obtain ⟨_, -, a1, -⟩ := h1 s; exact a1
    refine h4 (S.t s) (fun D _ D' _ j hj j' hj' e => ?_) s s' rfl ht.symm hs
    obtain ⟨b1, b2⟩ := hc' _ hs1 D (hA' D).1 (hA' D).2 D' (hA' D').1 (hA' D').2 j hj j' hj' e
    exact ⟨Subtype.ext b1, b2⟩
  · have a1 : S.sum i (fun _ => 1) = ∑ D ∈ A, (m D i : ℝ) := by
      rw [h2, ite_eq_left hi, ← Finset.sum_attach A]
      exact Finset.sum_congr rfl fun D _ => by simp
    have a2 := Finset.sum_filter_add_sum_filter_not 𝒟 (fun D => D ∉ 𝔐) fun D => (m D i : ℝ)
    have a3 : ∑ D ∈ 𝒟 with ¬ D ∉ 𝔐, (m D i : ℝ) ≤ ∑ D ∈ 𝔐, (m D i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun D hD => not_not.1 (Finset.mem_filter.1 hD).2) fun _ _ _ => Nat.cast_nonneg _
    have a4 : 0 ≤ ∑ D ∈ 𝒟 with ¬ D ∉ 𝔐, (m D i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have a5 := C.loss i hi
    rw [a1, ← a2, abs_le]
    constructor <;> linarith

/-- The number of all strings of type i over the cells, in terms of the numbers of the roots over the union of the cells. -/
theorem Cells.total (C : Cells len hgt T E U J w r r₀ η κ Φ 𝒟 𝔐 R m) {i : ι} (hi : i ∈ T) (h1 : 1 ≤ len i) :
    ∑ D ∈ 𝒟, (m D i : ℝ) = ((⋃ D ∈ 𝒟, R D (hgt i (len i))).ncard : ℝ) - ∑ θ ∈ E i, ((⋃ D ∈ 𝒟, R D θ).ncard : ℝ) := by
  have key : ∀ θ ∈ heights len hgt T E, ((⋃ D ∈ 𝒟, R D θ).ncard : ℝ) = ∑ D ∈ 𝒟, ((R D θ).ncard : ℝ) := fun θ hθ => by
    have a1 := Set.Finite.ncard_biUnion 𝒟.finite_toSet (s := fun D => R D θ) (fun _ _ => toFinite _) fun D hD D' hD' hne =>
      C.disj D hD D' hD' hne θ hθ θ hθ
    rw [finsum_mem_coe_finset] at a1
    rw [← Nat.cast_sum, ← a1]
    rfl
  rw [key _ (mem_heights hi h1 le_rfl), Finset.sum_congr rfl fun θ hθ => key θ (end_heights hi hθ), Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun D hD => ?_
  have a1 := C.count D hD i hi
  have a2 : (m D i : ℝ) + ∑ θ ∈ E i, ((R D θ).ncard : ℝ) = (R D (hgt i (len i))).ncard := by exact_mod_cast a1
  linarith

end Sample

/-! ### The numbers in probability -/

section Piece
variable {X Z ι 𝔻 : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
  {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {N : ℕ → ℕ}

/-- The mass of the string measure over a null set of centres is zero. -/
theorem strP_null (hD : Dn lam len ρ) {A : Set X} (hA : MeasurableSet A) (h0 : lam A = 0) :
    (strP lam len hgt ρ).real (A ×ˢ univ) = 0 := by
  refine (strP_rect hD hA MeasurableSet.univ).unique ?_
  have h1 : ∀ i, (mult len hgt i univ : ℝ) * ∫ x in A, ρ i x ∂lam = 0 := fun i => by
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, mul_zero]
  simp only [h1]
  exact hasSum_zero

/-- The mass over the part of J that is not covered by U_k tends to zero if the open sets U_k increase to J. -/
theorem rest_mass (hD : Dn lam len ρ) {J : Set X} (hJ0 : lam (frontier J) = 0) {U : ℕ → Set X} (hU : ∀ k, IsOpen (U k))
    (hUm : Monotone U) (hUJ : J ⊆ ⋃ k, U k) :
    Tendsto (fun k => (strP lam len hgt ρ).real ((closure J \ U k) ×ˢ univ)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (strP lam len hgt ρ) := strT_finite hD fun _ _ => strP_meas _ _
  generalize hμ : strP lam len hgt ρ = μ at this ⊢
  have a1 : Tendsto (μ ∘ fun k => (closure J \ U k) ×ˢ (univ : Set Z)) atTop
      (𝓝 (μ (⋂ k, (closure J \ U k) ×ˢ (univ : Set Z)))) :=
    tendsto_measure_iInter_atTop
      (fun k => ((isClosed_closure.measurableSet.diff (hU k).measurableSet).prod MeasurableSet.univ).nullMeasurableSet)
      (fun k k' hk => prod_mono_left (sdiff_subset_sdiff_right (hUm hk))) ⟨0, measure_ne_top _ _⟩
  have a2 : μ (⋂ k, (closure J \ U k) ×ˢ (univ : Set Z)) = 0 := by
    refine measure_mono_null (t := frontier J ×ˢ univ) (fun q hq => ⟨?_, mem_univ _⟩) ?_
    · rw [mem_iInter] at hq
      refine ⟨(hq 0).1.1, fun h1 => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hUJ (interior_subset h1))
      exact (hq k).1.2 hk
    · rw [← measureReal_eq_zero_iff (measure_ne_top _ _), ← hμ]
      exact strP_null hD isClosed_frontier.measurableSet hJ0
  rw [a2] at a1
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp a1

/-- `line_total` for finitely many heights at the same time. -/
theorem lines_total {μ : Measure (X × Z)} [IsFiniteMeasure μ] (h : RootsTo P N w μ) {U J : Set X} (hU : IsOpen U)
    (hJ : IsClosed J) (Θ : Finset Z) {δ : ℝ} (hδ : 0 < δ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r →
      ∀ᶠ a : Σ L, Ω L in likely P, ∀ θ ∈ Θ, ∀ R : Set (Fin (n a.1 a.2)),
        {i | ∃ q ∈ U ×ˢ Metric.ball θ r, w a.1 a.2 i = some q} ⊆ R →
        R ⊆ {i | ∃ q ∈ J ×ˢ Metric.closedBall θ r₀, w a.1 a.2 i = some q} →
          μ.real (U ×ˢ {θ}) - δ ≤ (R.ncard : ℝ) / N a.1 ∧ (R.ncard : ℝ) / N a.1 ≤ μ.real (J ×ˢ {θ}) + δ := by
  choose ρ₀ g2 g3 using fun θ => line_total h hU hJ θ hδ
  obtain ⟨r₀, g4, g5⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ θ ∈ Θ, r₀ ≤ ρ₀ θ := by
    rcases Θ.eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, by simp [e]⟩
    · obtain ⟨θ, -, hmin⟩ := Finset.exists_min_image _ ρ₀ e
      exact ⟨ρ₀ θ, g2 θ, hmin⟩
  refine ⟨r₀, g4, fun r hr => (Filter.eventually_all_finset _).2 fun θ hθ => ?_⟩
  have g6 : ∀ᶠ a : Σ L, Ω L in likely P, ∀ R : Set (Fin (n a.1 a.2)),
      {i | ∃ q ∈ U ×ˢ Metric.ball θ r, w a.1 a.2 i = some q} ⊆ R →
      R ⊆ {i | ∃ q ∈ J ×ˢ Metric.closedBall θ (ρ₀ θ), w a.1 a.2 i = some q} →
        μ.real (U ×ˢ {θ}) - δ ≤ (R.ncard : ℝ) / N a.1 ∧ (R.ncard : ℝ) / N a.1 ≤ μ.real (J ×ˢ {θ}) + δ := g3 θ r hr
  exact g6.mono fun a h1 R h2 h3 => h1 R h2 fun i hi => by
    obtain ⟨q, hq, e⟩ := h3 hi
    exact ⟨q, ⟨hq.1, Metric.closedBall_subset_closedBall (g5 θ hθ) hq.2⟩, e⟩

omit [Countable ι] in
/-- The choice of the error of the line totals. -/
theorem exists_err (T : Finset ι) (E : ι → Finset Z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' B : ℝ, 0 < δ' ∧ δ' * (4 * B) = δ ∧ ∀ i ∈ T, 1 + ((E i).card : ℝ) ≤ B := by
  have h0 : 0 ≤ ∑ i ∈ T, ((E i).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h1 : 0 < 4 * (1 + ∑ i ∈ T, ((E i).card : ℝ)) := by linarith
  exact ⟨δ / (4 * (1 + ∑ i ∈ T, ((E i).card : ℝ))), _, div_pos hδ h1, div_mul_cancel₀ _ h1.ne', fun i hi =>
    add_le_add_right (Finset.single_le_sum (f := fun i => ((E i).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) hi) 1⟩

/-- The number of the strings at one sample, from the bounds of `lines_total`. -/
theorem count_err (hD : Dn lam len ρ) [IsFiniteMeasure (strP lam len hgt ρ)] {T : Finset ι} {E : ι → Finset Z} {i : ι}
    (hE : ∀ i', (mult len hgt i' {hgt i (len i)} : ℤ) - ∑ θ ∈ E i, (mult len hgt i' {θ} : ℤ) =
      open Classical in if i' = i then 1 else 0) (hT : 1 ≤ len i) (hi : i ∈ T) {U J : Set X} (hJ0 : lam (frontier J) = 0)
    {n N : ℕ} {w : Fin n → Option (X × Z)} {r r₀ η κ : ℝ} {Φ : ι → X → Prop} {𝒟 𝔐 : Finset 𝔻} {R : 𝔻 → Z → Set (Fin n)}
    {m : 𝔻 → ι → ℕ} (C : Cells len hgt T E U J w r r₀ η κ Φ 𝒟 𝔐 R m) (hN : (0:ℝ) < N) {δ δ' B x : ℝ}
    (hU : (strP lam len hgt ρ).real ((closure J \ U) ×ˢ univ) ≤ δ')
    (h : ∀ θ ∈ heights len hgt T E, ∀ R : Set (Fin n), {i | ∃ q ∈ U ×ˢ Metric.ball θ r, w i = some q} ⊆ R →
      R ⊆ {i | ∃ q ∈ closure J ×ˢ Metric.closedBall θ r₀, w i = some q} →
        (strP lam len hgt ρ).real (U ×ˢ {θ}) - δ' ≤ (R.ncard : ℝ) / N ∧
          (R.ncard : ℝ) / N ≤ (strP lam len hgt ρ).real (closure J ×ˢ {θ}) + δ')
    (hB : 1 + ((E i).card : ℝ) ≤ B) (hδ : 0 < δ') (hδB : δ' * (4 * B) = δ) (hx : |x - ∑ D ∈ 𝒟, (m D i : ℝ)| ≤ δ' * N) :
    |x / N - ∫ y in J, ρ i y ∂lam| ≤ δ := by
  have b2 := strP_ends (hgt := hgt) hD (A := closure J) isClosed_closure.measurableSet i hE
  rw [setIntegral_congr_set (closure_ae_eq_of_null_frontier hJ0)] at b2
  generalize hμ : strP lam len hgt ρ = μ at *
  have b1 : ∀ θ ∈ heights len hgt T E,
      |((⋃ D ∈ 𝒟, R D θ).ncard : ℝ) / N - μ.real (closure J ×ˢ {θ})| ≤ 2 * δ' := fun θ hθ => by
    obtain ⟨c1, c2⟩ := h θ hθ (⋃ D ∈ 𝒟, R D θ) (fun j hj => mem_iUnion₂.2 (by
        obtain ⟨D, hD, hj⟩ := C.low θ hθ j hj
        exact ⟨D, hD, hj⟩)) fun j hj => by
      obtain ⟨D, hD, hj⟩ := mem_iUnion₂.1 hj
      obtain ⟨q, hq, e⟩ := C.up θ hθ D hD j hj
      exact ⟨q, ⟨subset_closure hq.1, hq.2⟩, e⟩
    have c3 : μ.real (closure J ×ˢ {θ}) ≤ μ.real (U ×ˢ {θ}) + μ.real ((closure J \ U) ×ˢ univ) := by
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      by_cases h1 : x ∈ U
      · exact .inl ⟨h1, hy⟩
      · exact .inr ⟨⟨hx, h1⟩, mem_univ _⟩
    rw [abs_le]
    constructor <;> linarith
  have b3 := C.total hi hT
  have b4 : ∑ D ∈ 𝒟, (m D i : ℝ) / N - ∫ y in J, ρ i y ∂lam =
      (((⋃ D ∈ 𝒟, R D (hgt i (len i))).ncard : ℝ) / N - μ.real (closure J ×ˢ {hgt i (len i)})) -
        ∑ θ ∈ E i, (((⋃ D ∈ 𝒟, R D θ).ncard : ℝ) / N - μ.real (closure J ×ˢ {θ})) := by
    rw [← Finset.sum_div, b3, ← b2, Finset.sum_sub_distrib, sub_div, Finset.sum_div]
    ring
  have b5 : |∑ θ ∈ E i, (((⋃ D ∈ 𝒟, R D θ).ncard : ℝ) / N - μ.real (closure J ×ˢ {θ}))| ≤ (E i).card * (2 * δ') := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun θ hθ => b1 θ (end_heights hi hθ)
  have b6 : |x / N - ∑ D ∈ 𝒟, (m D i : ℝ) / N| ≤ δ' := by
    rw [← Finset.sum_div, ← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact hx
  have b7 := abs_le.1 (b1 _ (mem_heights hi hT le_rfl))
  have b8 := abs_le.1 b5
  have b9 := abs_le.1 b6
  have b10 := mul_le_mul_of_nonneg_left hB hδ.le
  have b11 : 0 ≤ δ' * ((E i).card : ℝ) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- **Strings over an open set J of centres** (13b_precision.tex:294-327), for one interval of the paper.  Let the roots satisfy
the weak convergence of Theorem A(i), let the open sets U_k increase to J, whose boundary is a null set, and let there be, for all
k, r₀ and κ and suitable r > 0, with probability tending to one, cells as in `Cells` for U_k, J, with at most κN strings over the
cells in 𝔐 and the deviation η_L.  Then for every δ > 0, with probability tending to one, there are strings over J with types in
T, the deviation η_L and the numbers N∫_J ρ_i + O(δN), whose centres have the property Φ and are different for strings of one
type. -/
theorem piece_of_cells (hN : Tendsto N atTop atTop) (h : RootsTo P N w (strP lam len hgt ρ)) (hD : Dn lam len ρ)
    {T : Finset ι} (hT : ∀ i ∈ T, 1 ≤ len i) {E : ι → Finset Z}
    (hE : ∀ i ∈ T, ∀ i', (mult len hgt i' {hgt i (len i)} : ℤ) - ∑ θ ∈ E i, (mult len hgt i' {θ} : ℤ) =
      open Classical in if i' = i then 1 else 0)
    {J : Set X} (hJ0 : lam (frontier J) = 0) {U : ℕ → Set X} (hU : ∀ k, IsOpen (U k)) (hUm : Monotone U) (hUJ : J ⊆ ⋃ k, U k)
    {η : ℕ → ℝ} {Φ : ∀ L, Ω L → ι → X → Prop}
    (H : ∀ (k : ℕ) (r₀ : ℝ), 0 < r₀ → ∃ r : ℝ, 0 < r ∧ ∀ κ : ℝ, 0 < κ → ∀ᶠ a in likely P,
      ∃ (𝒟 𝔐 : Finset 𝔻) (R : 𝔻 → Z → Set (Fin (n a.1 a.2))) (m : 𝔻 → ι → ℕ),
        Cells len hgt T E (U k) J (w a.1 a.2) r r₀ (η a.1) (κ * N a.1) (Φ a.1 a.2) 𝒟 𝔐 R m)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∃ S : Strings len X (n L ω), OnPiece lam len hgt ρ T J (N L) (w L ω) (η L) δ S ∧
      (∀ s, Φ L ω (S.t s) (S.c s)) ∧ Sep S}) atTop (𝓝 0) := by
  classical
  have : IsFiniteMeasure (strP lam len hgt ρ) := strT_finite hD fun _ _ => strP_meas _ _
  obtain ⟨δ', B, hδ0, hδB, hB⟩ := exists_err T E hδ
  obtain ⟨k, hk⟩ := ((rest_mass (hgt := hgt) hD hJ0 hU hUm hUJ).eventually_le_const hδ0).exists
  obtain ⟨r₀, g4, g5⟩ := lines_total h (hU k) (isClosed_closure (s := J)) (heights len hgt T E) hδ0
  obtain ⟨r, hr, H⟩ := H k r₀ g4
  have g7 : ∀ᶠ a : Σ L, Ω L in likely P, 0 < N a.1 := (Trunc.likely_fst P hN).eventually_gt_atTop 0
  change ∀ᶠ a : Σ L, Ω L in likely P, ∃ S : Strings len X (n a.1 a.2),
    OnPiece lam len hgt ρ T J (N a.1) (w a.1 a.2) (η a.1) δ S ∧ (∀ s, Φ a.1 a.2 (S.t s) (S.c s)) ∧ Sep S
  filter_upwards [H δ' hδ0, g5 r hr, g7] with a ⟨𝒟, 𝔐, R, m, C⟩ g6 g7
  have hN0 : (0:ℝ) < N a.1 := by exact_mod_cast g7
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := C.strings hT
  refine ⟨S, ⟨s1, s2, fun i hi => ?_⟩, s3, s4⟩
  exact count_err hD (hE i hi) (hT i hi) hi hJ0 C hN0 hk g6 (hB i hi) hδ0 hδB (s5 i hi)
end Piece

#print axioms Cells.strings
#print axioms Cells.total
#print axioms piece_of_cells

end XXZ.AnnalsGibbs.TBA.Bridge.Six
