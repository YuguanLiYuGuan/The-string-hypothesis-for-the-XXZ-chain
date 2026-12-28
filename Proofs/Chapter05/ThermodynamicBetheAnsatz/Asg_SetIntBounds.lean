import AnnalsGibbs.ClaudeTBACut
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Combinatorics.Hall.Basic

/-!
Theorem A(ii), "Assignment of individual roots" (13_matching.tex, end): definitions and the lemmas for the counting argument.

The roots at a given length are w : Fin n → Option (X × Z), a centre coordinate and a height; `none` is a root at infinity or at
an end.  A string of type i has len i members at the heights hgt i 1, …, hgt i (len i).  G ⊆ X is the set of the physical centres:
all of X for periodic ends and the half 0 < x (0 < x < π on the circle) for open ends, where the other half contains the reflected
lifts of the same roots.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function

namespace XXZ.AnnalsGibbs.TBA.Asg
open Raw

/-! ### Strings formed by the roots -/

/-- A family of m disjoint strings formed by n roots.  The string s has the type t s, the centre c s and the len (t s) ≥ 1 members
a s 0, a s 1, …; no root is used twice. -/
structure Strings {ι : Type*} (len : ι → ℕ) (X : Type*) (n : ℕ) where
  /-- the number of strings -/
  m : ℕ
  /-- the types -/
  t : Fin m → ι
  /-- the centres -/
  c : Fin m → X
  /-- the members -/
  a : ∀ s, Fin (len (t s)) → Fin n
  pos : ∀ s, 1 ≤ len (t s)
  /-- the strings are disjoint -/
  inj : Function.Injective fun p : Σ s, Fin (len (t s)) => a p.1 p.2

/-- The number of the roots w_i in U. -/
def hits {n : ℕ} {Y : Type*} (w : Fin n → Option Y) (U : Set Y) : ℕ := {i | ∃ q ∈ U, w i = some q}.ncard

namespace Strings
variable {X Z ι : Type*} {len : ι → ℕ} {n : ℕ}

/-- The centres lie in G, and every member is a root over G at a distance ≤ ε from its ideal position (c, θ_{t,k}).  The distance
on X × Z is the larger of the distances of the two coordinates; the distance in the rapidity plane is at most √2 times larger. -/
def Near [PseudoMetricSpace X] [PseudoMetricSpace Z] (S : Strings len X n) (hgt : ι → ℕ → Z) (G : Set X)
    (w : Fin n → Option (X × Z)) (ε : ℝ) : Prop :=
  (∀ s, S.c s ∈ G) ∧ ∀ s k, ∃ q, w (S.a s k) = some q ∧ q.1 ∈ G ∧ dist q (S.c s, hgt (S.t s) (k+1)) ≤ ε

/-- The roots that belong to no string and do not lie over the exterior of G.  For G = X these are all roots outside the strings,
including the roots at infinity or at an end; for open ends only the lifts in the open reflected half are omitted. -/
def rest [TopologicalSpace X] (S : Strings len X n) (G : Set X) (w : Fin n → Option (X × Z)) : Set (Fin n) :=
  {i | (∀ s k, S.a s k ≠ i) ∧ ∀ q, w i = some q → q.1 ∈ closure G}

open Classical in
/-- The sum of f over the centres of the strings of type i. -/
def sum (S : Strings len X n) (i : ι) (f : X → ℝ) : ℝ := ∑ s with S.t s = i, f (S.c s)

theorem Near.mono [PseudoMetricSpace X] [PseudoMetricSpace Z] {S : Strings len X n} {hgt : ι → ℕ → Z} {G : Set X}
    {w : Fin n → Option (X × Z)} {ε ε' : ℝ} (h : S.Near hgt G w ε) (hε : ε ≤ ε') : S.Near hgt G w ε' :=
  ⟨h.1, fun s k => let ⟨q, h1, h2, h3⟩ := h.2 s k; ⟨q, h1, h2, h3.trans hε⟩⟩

/-- The roots over the exterior of G, the members of the strings and the remaining roots are disjoint. -/
theorem count [PseudoMetricSpace X] [PseudoMetricSpace Z] {S : Strings len X n} {hgt : ι → ℕ → Z} {G : Set X}
    {w : Fin n → Option (X × Z)} {ε : ℝ} (h : S.Near hgt G w ε) :
    (S.rest G w).ncard + ∑ s, len (S.t s) + hits w ((closure G)ᶜ ×ˢ univ) = n := by
  classical
  set R := range fun p : Σ s, Fin (len (S.t s)) => S.a p.1 p.2 with hR
  set E : Set (Fin n) := {i | ∃ q ∈ (closure G)ᶜ ×ˢ (univ : Set Z), w i = some q} with hE
  have h1 : R.ncard = ∑ s, len (S.t s) := by
    rw [hR, ← image_univ, ncard_image_of_injective _ S.inj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  have h2 : Disjoint R E := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s, k⟩, rfl⟩ ⟨q, hq, hw⟩
    obtain ⟨q', h3, h4, -⟩ := h.2 s k
    have h5 : some q = some q' := hw.symm.trans h3
    rw [Option.some.inj h5] at hq
    exact hq.1 (subset_closure h4)
  have h3 : S.rest G w = (R ∪ E)ᶜ := by
    ext i
    simp only [rest, mem_ofPred_eq, mem_compl_iff, mem_union, not_or]
    refine and_congr ?_ ?_
    · rw [hR]
      simp only [mem_range, Sigma.exists, not_exists]
    · rw [hE]
      simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, not_exists, not_and, mem_compl_iff]
      exact forall_congr' fun q => ⟨fun h6 h7 h8 => h7 (h6 h8), fun h6 h8 => by by_contra h7; exact h6 h7 h8⟩
  have h4 := ncard_add_ncard_compl (R ∪ E)
  rw [ncard_union_eq h2, h1, ← h3, Nat.card_eq_fintype_card, Fintype.card_fin] at h4
  change _ + _ + E.ncard = n
  omega

end Strings

/-! ### The string measure of a rectangle -/

section Rect
variable {X Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ}

/-- The measure Σ_i Σ_{k=1}^{len i} (x ↦ (x, θ_{i,k}))_*(ρ_i dλ) of (1.6) on X × Z. -/
abbrev strP (lam : Measure X) (len : ι → ℕ) (hgt : ι → ℕ → Z) (ρ : ι → X → ℝ) : Measure (X × Z) :=
  strT lam len (fun i k x => (x, hgt i k)) ρ

open Classical in
/-- The number of members of a string of type i with height in O. -/
def mult (len : ι → ℕ) (hgt : ι → ℕ → Z) (i : ι) (O : Set Z) : ℕ := {k ∈ Finset.Icc 1 (len i) | hgt i k ∈ O}.card

theorem mult_le (i : ι) (O : Set Z) : mult len hgt i O ≤ len i := by
  classical
  unfold mult
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]; omega

theorem mult_univ (i : ι) : mult len hgt i univ = len i := by
  classical
  unfold mult
  simp

theorem mult_mono (i : ι) {O O' : Set Z} (h : O ⊆ O') : mult len hgt i O ≤ mult len hgt i O' := by
  classical
  unfold mult
  exact Finset.card_le_card fun k hk => by
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, h hk.2⟩

theorem strP_meas (i : ι) (k : ℕ) : Measurable fun x : X => (x, hgt i k) := measurable_id.prodMk measurable_const

theorem setInt_bounds (h : Dn lam len ρ) (A : Set X) {i : ι} (hi : 1 ≤ len i) :
    0 ≤ ∫ x in A, ρ i x ∂lam ∧ ∫ x in A, ρ i x ∂lam ≤ ∫ x, ρ i x ∂lam :=
  ⟨setIntegral_nonneg_of_ae (h.nonneg i hi), setIntegral_le_integral (h.int i hi) (h.nonneg i hi)⟩

theorem mult_nonneg (h : Dn lam len ρ) (A : Set X) (O : Set Z) (i : ι) : 0 ≤ (mult len hgt i O : ℝ) * ∫ x in A, ρ i x ∂lam := by
  rcases Nat.eq_zero_or_pos (len i) with e | e
  · have h1 : mult len hgt i O = 0 := Nat.le_zero.1 (e ▸ mult_le i O)
    rw [h1, Nat.cast_zero, zero_mul]
  · exact mul_nonneg (Nat.cast_nonneg _) (setInt_bounds h A e).1

/-- μ(A × O) = Σ_i #{k : θ_{i,k} ∈ O} ∫_A ρ_i. -/
theorem strP_rect (h : Dn lam len ρ) {A : Set X} (hA : MeasurableSet A) {O : Set Z} (hO : MeasurableSet O) :
    HasSum (fun i => (mult len hgt i O : ℝ) * ∫ x in A, ρ i x ∂lam) ((strP lam len hgt ρ).real (A ×ˢ O)) := by
  classical
  have h1 := mult_nonneg (hgt := hgt) h A O
  have h2 : Summable fun i => (mult len hgt i O : ℝ) * ∫ x in A, ρ i x ∂lam := by
    refine Summable.of_nonneg_of_le h1 (fun i => ?_) h.summ
    rcases Nat.eq_zero_or_pos (len i) with e | e
    · have h3 : mult len hgt i O = 0 := Nat.le_zero.1 (e ▸ mult_le i O)
      rw [h3, e]; simp
    · have h3 := setInt_bounds h A e
      exact mul_le_mul (Nat.cast_le.2 (mult_le i O)) h3.2 h3.1 (Nat.cast_nonneg _)
  have h3 : strP lam len hgt ρ (A ×ˢ O) = ∑' i, ENNReal.ofReal ((mult len hgt i O : ℝ) * ∫ x in A, ρ i x ∂lam) := by
    unfold strP strT
    rw [Measure.sum_apply _ (hA.prod hO)]
    refine tsum_congr fun i => ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    have h4 : ∀ k ∈ Finset.Icc 1 (len i), ((lam.withDensity fun x => ENNReal.ofReal (ρ i x)).map fun x => (x, hgt i k)) (A ×ˢ O) =
        if hgt i k ∈ O then ENNReal.ofReal (∫ x in A, ρ i x ∂lam) else 0 := by
      intro k hk
      have hi : 1 ≤ len i := by have := Finset.mem_Icc.1 hk; omega
      rw [Measure.map_apply (strP_meas i k) (hA.prod hO)]
      split_ifs with h5
      · have e : (fun x : X => (x, hgt i k)) ⁻¹' (A ×ˢ O) = A := by ext x; simp [h5]
        rw [e, withDensity_apply _ hA,
          ofReal_integral_eq_lintegral_ofReal (h.int i hi).integrableOn (ae_restrict_of_ae (h.nonneg i hi))]
      · have e : (fun x : X => (x, hgt i k)) ⁻¹' (A ×ˢ O) = ∅ := by ext x; simp [h5]
        rw [e, measure_empty]
    rw [Finset.sum_congr rfl h4, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    rfl
  have h5 : (strP lam len hgt ρ).real (A ×ˢ O) = ∑' i, (mult len hgt i O : ℝ) * ∫ x in A, ρ i x ∂lam := by
    rw [measureReal_def, h3, ← ENNReal.ofReal_tsum_of_nonneg h1 h2, ENNReal.toReal_ofReal (tsum_nonneg h1)]
  rw [h5]
  exact h2.hasSum

end Rect

/-! ### A partition into small open pieces -/

/-- Finitely many disjoint open pieces of G of radius at most δ carry all but δ of the integrals of finitely many functions. -/
theorem pieces {X ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (lam : Measure X) [SFinite lam] {G : Set X} (hG : IsOpen G) (S : Finset ι) {ρ : ι → X → ℝ}
    (hρ : ∀ i ∈ S, IntegrableOn (ρ i) G lam) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Finset ℕ) (I : ℕ → Set X) (c : ℕ → X), (∀ a ∈ A, IsOpen (I a) ∧ I a ⊆ G ∧ c a ∈ I a ∧ ∀ x ∈ I a, dist x (c a) ≤ δ) ∧
      Pairwise (Disjoint on I) ∧ ∀ i ∈ S, |∫ x in G, ρ i x ∂lam - ∑ a ∈ A, ∫ x in I a, ρ i x ∂lam| ≤ δ := by
  classical
  -- balls with null boundary
  have h1 : ∀ x : X, ∃ r ∈ Ioo 0 (δ/2), lam (frontier (Metric.ball x r)) = 0 := fun x => by
    obtain ⟨r, hr, h⟩ := exists_null_frontier_thickening lam {x} (half_pos hδ)
    exact ⟨r, hr, by rwa [Metric.thickening_singleton] at h⟩
  choose r hr hr0 using h1
  obtain ⟨s, hs, hU⟩ := TopologicalSpace.countable_cover_nhds fun x => Metric.ball_mem_nhds x (hr x).1
  have hne : s.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hU.symm ▸ mem_univ (Classical.arbitrary X))
    exact ⟨x, hx⟩
  obtain ⟨e, rfl⟩ := hs.exists_eq_range hne
  rw [biUnion_range] at hU
  let B : ℕ → Set X := fun k => Metric.ball (e k) (r (e k))
  let D : ℕ → Set X := fun k => (G ∩ B k) \ ⋃ l ∈ Finset.range k, closure (B l)
  have hDo : ∀ k, IsOpen (D k) := fun k =>
    (hG.inter Metric.isOpen_ball).sdiff (isClosed_biUnion_finset fun l _ => isClosed_closure)
  have hDG : ∀ k, D k ⊆ G := fun k x hx => hx.1.1
  have hDd : Pairwise (Disjoint on D) := (pairwise_disjoint_on D).2 fun l k hlk => by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.2 (mem_biUnion (Finset.mem_range.2 hlk) (subset_closure hx.1.2))
  have hDU : lam (G \ ⋃ k, D k) = 0 := by
    refine measure_mono_null (t := ⋃ k, frontier (B k)) (fun x hx => ?_) (measure_iUnion_null fun k => hr0 _)
    by_contra hc
    rw [mem_iUnion, not_exists] at hc
    have h2 : ∃ k, x ∈ B k := mem_iUnion.1 (hU.symm ▸ mem_univ x)
    refine hx.2 (mem_iUnion.2 ⟨Nat.find h2, ⟨hx.1, Nat.find_spec h2⟩, fun h3 => ?_⟩)
    simp only [mem_iUnion, Finset.mem_range, exists_prop] at h3
    obtain ⟨l, hl, hx3⟩ := h3
    exact hc l (by rw [Metric.isOpen_ball.frontier_eq]; exact ⟨hx3, Nat.find_min h2 hl⟩)
  have h3 : ∀ i ∈ S, HasSum (fun k => ∫ x in D k, ρ i x ∂lam) (∫ x in G, ρ i x ∂lam) := fun i hi => by
    have h4 := hasSum_integral_iUnion (fun k => (hDo k).measurableSet) hDd ((hρ i hi).mono_set (iUnion_subset hDG))
    have h5 : (⋃ k, D k : Set X) =ᵐ[lam] G :=
      ae_eq_set.2 ⟨measure_mono_null (fun x hx => (hx.2 (iUnion_subset hDG hx.1)).elim) measure_empty, hDU⟩
    rwa [setIntegral_congr_set h5] at h4
  have h4 : ∀ᶠ n in atTop, ∀ i ∈ S, |∫ x in G, ρ i x ∂lam - ∑ a ∈ Finset.range n, ∫ x in D a, ρ i x ∂lam| ≤ δ := by
    refine (Filter.eventually_all_finset S).2 fun i hi => ?_
    filter_upwards [Metric.tendsto_nhds.1 (h3 i hi).tendsto_sum_nat δ hδ] with n hn
    rw [abs_sub_comm]
    exact hn.le
  obtain ⟨n, hn⟩ := h4.exists
  refine ⟨{a ∈ Finset.range n | (D a).Nonempty}, D, fun a => if h : (D a).Nonempty then h.some else Classical.arbitrary X,
    fun a ha => ?_, hDd, fun i hi => ?_⟩
  · have h5 := (Finset.mem_filter.1 ha).2
    simp only [dite_eq_left h5]
    refine ⟨hDo a, hDG a, h5.some_mem, fun x hx => ?_⟩
    have h6 : dist x (e a) < r (e a) := hx.1.2
    have h7 : dist h5.some (e a) < r (e a) := h5.some_mem.1.2
    have h8 := (hr (e a)).2
    have h9 := dist_triangle_right x h5.some (e a)
    linarith
  · rw [Finset.sum_filter_of_ne fun a _ ha => ?_]
    · exact hn i hi
    · rw [nonempty_iff_ne_empty]
      rintro h5
      exact ha (by rw [h5, setIntegral_empty])

/-! ### Choice without replacement -/

/-- Members p with target sets T (g p) that depend only on a rectangle g p and are disjoint for different rectangles: if each
target set has at least as many points as there are members of this rectangle, the members can be placed injectively. -/
theorem choose_inj {P β α : Type*} [Finite P] [Finite α] (g : P → β) (T : β → Set α)
    (hd : ∀ p p', g p ≠ g p' → Disjoint (T (g p)) (T (g p'))) (hc : ∀ p₀, {p | g p = g p₀}.ncard ≤ (T (g p₀)).ncard) :
    ∃ f : P → α, Function.Injective f ∧ ∀ p, f p ∈ T (g p) := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite α
  let T' : β → Finset α := fun b => (T b).toFinset
  obtain ⟨f, h1, h2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective fun p => T' (g p)).1 fun s => by
    have e1 : (s.biUnion fun p => T' (g p)) = (s.image g).biUnion T' := Finset.image_biUnion.symm
    rw [e1, Finset.card_biUnion, Finset.card_eq_sum_card_image g s]
    · refine Finset.sum_le_sum fun b hb => ?_
      obtain ⟨p₀, -, rfl⟩ := Finset.mem_image.1 hb
      have h3 := hc p₀
      rw [ncard_eq_toFinset_card', ncard_eq_toFinset_card'] at h3
      refine (Finset.card_le_card fun p hp => ?_).trans h3
      rw [Finset.mem_filter] at hp
      rw [mem_toFinset]
      exact hp.2
    · intro b hb b' hb' hne
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
      exact Set.disjoint_toFinset.2 (hd p p' hne)
  exact ⟨f, h1, fun p => mem_toFinset.1 (h2 p)⟩

/-- A list of strings with q i a strings of type i in the piece a. -/
theorem requests {ι : Type*} (S : Finset ι) (A : Finset ℕ) (q : ι → ℕ → ℕ) :
    ∃ (m : ℕ) (t : Fin m → ι) (u : Fin m → ℕ), (∀ s, t s ∈ S ∧ u s ∈ A) ∧
      ∀ F : ι → ℕ → ℝ, ∑ s, F (t s) (u s) = ∑ a ∈ A, ∑ i ∈ S, (q i a : ℝ) * F i a := by
  let W : Finset (Σ _ : ℕ, Σ _ : ι, ℕ) := A.sigma fun a => S.sigma fun i => Finset.range (q i a)
  let e := W.equivFin
  refine ⟨W.card, fun s => (e.symm s).1.2.1, fun s => (e.symm s).1.1, fun s => ?_, fun F => ?_⟩
  · have h1 := (e.symm s).2
    rw [Finset.mem_sigma, Finset.mem_sigma] at h1
    exact ⟨h1.2.1, h1.1⟩
  · rw [Equiv.sum_comp e.symm fun x : W => F x.1.2.1 x.1.1, Finset.sum_coe_sort W fun x => F x.2.1 x.1, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ _s ∈ Finset.range (q i a), F i a = _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The total demand on one rectangle does not exceed N(Σ_i m_i J_i - δ), if it is positive. -/
theorem demand {ι : Type*} (S : Finset ι) {J : ι → ℝ} (hJ : ∀ i ∈ S, 0 ≤ J i) (μ : ι → ℕ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {h : ℕ} (hh : (N:ℝ) * ((∑ i ∈ S, (μ i : ℝ) * J i) - δ) ≤ h) :
    ∑ i ∈ S, (⌊(N:ℝ) * (J i - δ)⌋₊ : ℝ) * μ i ≤ h := by
  have h1 : ∀ i ∈ S, (⌊(N:ℝ) * (J i - δ)⌋₊ : ℝ) * μ i ≤ N * (μ i * J i) := fun i hi => by
    have h2 : (⌊(N:ℝ) * (J i - δ)⌋₊ : ℝ) ≤ N * J i := by
      refine (Nat.cast_le.2 (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (sub_le_self _ hδ.le) (Nat.cast_nonneg N)))).trans ?_
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hJ i hi))
    calc _ ≤ (N * J i) * μ i := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = _ := by ring
  by_cases h0 : ∀ i ∈ S, (⌊(N:ℝ) * (J i - δ)⌋₊ : ℝ) * μ i = 0
  · rw [Finset.sum_eq_zero h0]; exact Nat.cast_nonneg h
  push Not at h0
  obtain ⟨i₀, hi₀, h2⟩ := h0
  have h3 : 1 ≤ ⌊(N:ℝ) * (J i₀ - δ)⌋₊ := Nat.one_le_iff_ne_zero.2 fun h4 => h2 (by rw [h4]; simp)
  have h4 : (1:ℝ) ≤ μ i₀ := by
    have : 1 ≤ μ i₀ := Nat.one_le_iff_ne_zero.2 fun h4 => h2 (by rw [h4]; simp)
    exact_mod_cast this
  have h5 : (⌊(N:ℝ) * (J i₀ - δ)⌋₊ : ℝ) ≤ N * (J i₀ - δ) :=
    Nat.floor_le (zero_le_one.trans (Nat.floor_pos.1 h3))
  have h6 : (⌊(N:ℝ) * (J i₀ - δ)⌋₊ : ℝ) * μ i₀ ≤ N * (μ i₀ * J i₀) - N * δ := by
    have h7 : (0:ℝ) ≤ N * δ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h5 (zero_le_one.trans h4)]
  classical
  rw [← Finset.add_sum_erase S _ hi₀]
  rw [← Finset.add_sum_erase S _ hi₀] at hh
  have h7 := Finset.sum_le_sum fun i (hi : i ∈ S.erase i₀) => h1 i (Finset.mem_of_mem_erase hi)
  rw [← Finset.mul_sum] at h7
  refine le_trans (add_le_add h6 h7) (le_trans (le_of_eq ?_) hh)
  ring

#print axioms Strings.count
#print axioms strP_rect
#print axioms pieces
#print axioms choose_inj
#print axioms requests
#print axioms demand

end XXZ.AnnalsGibbs.TBA.Asg
end
