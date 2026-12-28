import Bridge.SixGlue
import Mathlib.Logic.Equiv.Nat

/-!
The pieces for Theorem 6.1 (13b_precision.tex, l. 205-210, 324-327): open intervals of centres whose closure avoids the excluded
points.

* `exhausts_of`: `Exhausts` from countable families of pieces that contain almost every point of G in the limit;
* `pieceR`, `exhausts_line`: intervals (x₁,x₂) in ℝ with [x₁,x₂] ⊆ G∖{0}, G = ℝ or (0,∞) (Δ ≤ 1); `exhausts_line_of`: the same for
  the intervals whose closure lies in one of given open sets that cover almost every point of G;
* `pieceC`, `exhausts_circle`: intervals of ℝ/2πℤ inside (0,π) or (π,2π), G the circle or 0 < x < π (Δ > 1);
* `intervals_line`, `intervals_circle`, `compact_cover`: countably many compact intervals such that each compact set in G without
  the excluded points lies in the union of finitely many of them.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Lim

section General
variable {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {lam : Measure X} {len : ι → ℕ}
  {ρ : ι → X → ℝ} {G : Set X}

/-- Countable families I m k, k ∈ K m, of disjoint small pieces such that almost every point of G belongs to a piece of the m-th
family for all large m. -/
theorem exhausts_of (hD : Dn lam len ρ) (hG : IsOpen G) {𝒥 : Set (Set X)}
    (h : ∀ δ : ℝ, 0 < δ → ∃ (K : ℕ → Set ℤ) (I : ℕ → ℤ → Set X) (c : ℕ → ℤ → X),
      (∀ m, ∀ k ∈ K m, I m k ∈ 𝒥 ∧ IsOpen (I m k) ∧ I m k ⊆ G ∧ c m k ∈ I m k ∧ ∀ x ∈ I m k, dist x (c m k) ≤ δ) ∧
      (∀ m, (K m).PairwiseDisjoint (I m)) ∧ ∀ᵐ x ∂lam, x ∈ G → ∀ᶠ m in atTop, ∃ k ∈ K m, x ∈ I m k) :
    Exhausts lam len ρ G 𝒥 := by
  classical
  intro T hT δ hδ
  obtain ⟨K, I, c, h1, h2, h3⟩ := h δ hδ
  set U : ℕ → Set X := fun m => ⋃ k : K m, I m k with hU
  have hUm : ∀ m, MeasurableSet (U m) := fun m => MeasurableSet.iUnion fun k => (h1 m k k.2).2.1.measurableSet
  have hUG : ∀ m, U m ⊆ G := fun m => iUnion_subset fun k => (h1 m k k.2).2.2.1
  -- the part of G outside the m-th family
  have h4 : ∀ i ∈ T, Tendsto (fun m => ∫ x in U m, ρ i x ∂lam) atTop (𝓝 (∫ x in G, ρ i x ∂lam)) := by
    intro i hi
    have e1 : ∀ m, ∫ x in U m, ρ i x ∂lam = ∫ x in G, (U m).indicator (ρ i) x ∂lam := fun m => by
      rw [setIntegral_indicator (hUm m), inter_eq_self_of_subset_right (hUG m)]
    simp only [e1]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ i x‖)
      (fun m => ((hD.int i (hT i hi)).integrableOn.indicator (hUm m)).aestronglyMeasurable) (hD.int i (hT i hi)).integrableOn.norm
      (fun m => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _) ?_
    rw [ae_restrict_iff' hG.measurableSet]
    filter_upwards [h3] with x hx hxG
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx hxG] with m hm
    obtain ⟨k, hk, hxk⟩ := hm
    rw [indicator_of_mem (mem_iUnion.2 ⟨⟨k, hk⟩, hxk⟩)]
  obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ T, |∫ x in U m, ρ i x ∂lam - ∫ x in G, ρ i x ∂lam| < δ/2 := by
    have := (Filter.eventually_all_finset T).2 fun i hi => (h4 i hi).eventually (Metric.ball_mem_nhds _ (half_pos hδ))
    obtain ⟨m, hm⟩ := this.exists
    exact ⟨m, fun i hi => by simpa [Real.dist_eq] using hm i hi⟩
  -- finitely many members
  have h5 : ∀ i ∈ T, HasSum (fun k : K m => ∫ x in I m k, ρ i x ∂lam) (∫ x in U m, ρ i x ∂lam) := fun i hi =>
    hasSum_integral_iUnion (fun k => (h1 m k k.2).2.1.measurableSet)
      (fun a b hab => h2 m a.2 b.2 fun e => hab (Subtype.ext e)) (hD.int i (hT i hi)).integrableOn
  obtain ⟨B, hB⟩ : ∃ B : Finset (K m), ∀ i ∈ T, |∑ k ∈ B, ∫ x in I m k, ρ i x ∂lam - ∫ x in U m, ρ i x ∂lam| < δ/2 := by
    have := (Filter.eventually_all_finset T).2 fun i hi => (h5 i hi).eventually (Metric.ball_mem_nhds _ (half_pos hδ))
    obtain ⟨B, hB⟩ := this.exists
    exact ⟨B, fun i hi => by simpa [Real.dist_eq] using hB i hi⟩
  -- the numbering by ℕ
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let B' : Finset ℤ := B.map (Function.Embedding.subtype _)
  have hB' : ∀ k ∈ B', k ∈ K m := fun k hk => by
    obtain ⟨k', -, rfl⟩ := Finset.mem_map.1 hk
    exact k'.2
  have hsum : ∀ i, ∑ a ∈ B'.map e.toEmbedding, ∫ x in (if e.symm a ∈ B' then I m (e.symm a) else ∅), ρ i x ∂lam =
      ∑ k ∈ B, ∫ x in I m k, ρ i x ∂lam := fun i => by
    rw [Finset.sum_map]
    have : ∀ k ∈ B', ∫ x in (if e.symm (e.toEmbedding k) ∈ B' then I m (e.symm (e.toEmbedding k)) else ∅), ρ i x ∂lam =
        ∫ x in I m k, ρ i x ∂lam := fun k hk => by
      rw [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, ite_eq_left hk]
    rw [Finset.sum_congr rfl this, Finset.sum_map]
    rfl
  refine ⟨B'.map e.toEmbedding, fun a => if e.symm a ∈ B' then I m (e.symm a) else ∅, fun a => c m (e.symm a),
    fun a ha => ?_, fun a b hab => ?_, fun i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 ha
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, ite_eq_left hk]
    exact h1 m k (hB' k hk)
  · change Disjoint (if e.symm a ∈ B' then I m (e.symm a) else ∅) (if e.symm b ∈ B' then I m (e.symm b) else ∅)
    split_ifs with h6 h7 h7
    · exact h2 m (hB' _ h6) (hB' _ h7) fun h => hab (e.symm.injective h)
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
  · rw [hsum]
    have a1 := abs_lt.1 (hm i hi)
    have a2 := abs_lt.1 (hB i hi)
    rw [abs_le]
    constructor <;> linarith

end General

/-! ### A grid -/

/-- A point that is not a multiple of h lies strictly between two consecutive multiples. -/
theorem grid {h x : ℝ} (hh : 0 < h) (hx : ∀ k : ℤ, x ≠ k * h) : ⌊x / h⌋ * h < x ∧ x < (⌊x / h⌋ + 1) * h := by
  have h1 := Int.floor_le (x / h)
  have h2 := Int.lt_floor_add_one (x / h)
  rw [le_div_iff₀ hh] at h1
  rw [div_lt_iff₀ hh] at h2
  exact ⟨lt_of_le_of_ne h1 (hx _).symm, h2⟩

theorem grid_disjoint {h : ℝ} (hh : 0 < h) {k k' : ℤ} (hk : k ≠ k') {x : ℝ} (h1 : x ∈ Ioo (k * h) ((k + 1) * h))
    (h2 : x ∈ Ioo (k' * h) ((k' + 1) * h)) : False := by
  have key : ∀ {k k' : ℤ}, x ∈ Ioo (k * h) ((k + 1) * h) → x ∈ Ioo (k' * h) ((k' + 1) * h) → k < k' + 1 := fun h1 h2 => by
    have : (_ : ℝ) * h < (_ + 1) * h := h1.1.trans h2.2
    exact_mod_cast lt_of_mul_lt_mul_right this hh.le
  have a1 := key h1 h2
  have a2 := key h2 h1
  omega

/-! ### The line -/

/-- The open intervals of centres on ℝ whose closure lies in a member of 𝒱. -/
def piecesIn (𝒱 : Set (Set ℝ)) : Set (Set ℝ) := {J | ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ (∃ V ∈ 𝒱, Icc x₁ x₂ ⊆ V) ∧ J = Ioo x₁ x₂}

/-- If the open sets V ∈ 𝒱 cover almost every point of G, the open intervals whose closure lies in one of them exhaust G. -/
theorem exhausts_line_of {ι : Type*} {len : ι → ℕ} {ρ : ι → ℝ → ℝ} (e : Ends) (hD : Dn volume len ρ) {𝒱 : Set (Set ℝ)}
    (hV : ∀ V ∈ 𝒱, IsOpen V ∧ V ⊆ halfR e) (hcov : ∀ᵐ x : ℝ, x ∈ halfR e → ∃ V ∈ 𝒱, x ∈ V) :
    Exhausts volume len ρ (halfR e) (piecesIn 𝒱) := by
  refine exhausts_of hD (halfR_open e) fun δ hδ => ?_
  let h : ℕ → ℝ := fun m => δ / (m + 1)
  have hh : ∀ m, 0 < h m := fun m => by positivity
  have hh1 : ∀ m, h m ≤ δ := fun m => div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hh2 : Tendsto h atTop (𝓝 0) := by
    simpa [h, div_eq_mul_inv, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  refine ⟨fun m => {k | ∃ V ∈ 𝒱, Icc (k * h m) ((k + 1) * h m) ⊆ V}, fun m k => Ioo (k * h m) ((k + 1) * h m),
    fun m k => (k + 1/2) * h m, fun m k hk => ⟨⟨_, _, ?_, hk, rfl⟩, isOpen_Ioo, fun x hx => ?_, ⟨?_, ?_⟩, fun x hx => ?_⟩,
    fun m k _ k' _ hkk => ?_, ?_⟩
  · nlinarith [hh m]
  · obtain ⟨V, h1, h2⟩ := hk
    exact (hV V h1).2 (h2 (Ioo_subset_Icc_self hx))
  · nlinarith [hh m]
  · nlinarith [hh m]
  · rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith [hh m, hh1 m, hx.1, hx.2]
  · exact disjoint_left.2 fun x h1 h2 => grid_disjoint (hh m) hkk h1 h2
  · have h1 : (⋃ m : ℕ, ⋃ k : ℤ, ({(k:ℝ) * h m} : Set ℝ)).Countable := countable_iUnion fun m => countable_iUnion fun k =>
      countable_singleton _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h1.measure_zero volume), hcov] with x hx hxV hxG
    have hx1 : ∀ m (k : ℤ), x ≠ k * h m := fun m k h => hx (mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨k, h⟩⟩)
    obtain ⟨V, h2, h3⟩ := hxV hxG
    obtain ⟨δ', h4, h5⟩ := Metric.isOpen_iff.1 (hV V h2).1 x h3
    filter_upwards [hh2.eventually (gt_mem_nhds h4)] with m hm
    obtain ⟨g1, g2⟩ := grid (hh m) (hx1 m)
    refine ⟨⌊x / h m⌋, ⟨V, h2, fun y hy => h5 ?_⟩, g1, g2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> nlinarith [hy.1, hy.2]

/-- The open intervals of centres on ℝ whose closure lies in G and avoids 0. -/
def pieceR (e : Ends) : Set (Set ℝ) := {J | ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ Icc x₁ x₂ ⊆ halfR e \ {0} ∧ J = Ioo x₁ x₂}

theorem exhausts_line {ι : Type*} {len : ι → ℕ} {ρ : ι → ℝ → ℝ} (e : Ends) (hD : Dn volume len ρ) :
    Exhausts volume len ρ (halfR e) (pieceR e) := by
  have h1 : pieceR e = piecesIn {halfR e \ {0}} := by
    ext J
    simp [pieceR, piecesIn]
  rw [h1]
  refine exhausts_line_of e hD (fun V hV => ?_) ?_
  · rw [mem_singleton_iff.1 hV]
    exact ⟨(halfR_open e).sdiff isClosed_singleton, sdiff_subset⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0:ℝ))] with x hx hxG
    exact ⟨_, rfl, hxG, hx⟩

/-- Sets K_l such that every point of A has some K_l as a neighbourhood cover each compact part of A by finitely many. -/
theorem compact_cover {X : Type*} [TopologicalSpace X] {A : Set X} {K : ℕ → Set X} (h : ∀ x ∈ A, ∃ l, K l ∈ 𝓝 x) {C : Set X}
    (hC : IsCompact C) (hCA : C ⊆ A) : ∃ m, C ⊆ ⋃ l ≤ m, K l := by
  choose! l hl using h
  obtain ⟨t, h1, h2⟩ := hC.elim_nhds_subcover (fun x => K (l x)) fun x hx => hl x (hCA hx)
  refine ⟨t.sup l, fun x hx => ?_⟩
  obtain ⟨y, h3, h4⟩ := mem_iUnion₂.1 (h2 hx)
  exact mem_iUnion₂.2 ⟨l y, Finset.le_sup h3, h4⟩

/-- Rational intervals around the points of an open set. -/
theorem rat_interval {V : Set ℝ} (hV : IsOpen V) {x : ℝ} (hx : x ∈ V) :
    ∃ p : ℚ × ℚ, (p.1:ℝ) < x ∧ x < p.2 ∧ Icc (p.1:ℝ) p.2 ⊆ V := by
  obtain ⟨δ, h1, h2⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨p, h3, h4⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨q, h5, h6⟩ := exists_rat_btwn (show x < x + δ by linarith)
  refine ⟨(p, q), h4, h5, fun y hy => h2 ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- **A sequence of compact intervals in G∖{0}** whose interiors cover it: every compact subset lies in the union of finitely
many of them. -/
theorem intervals_line (e : Ends) : ∃ a b : ℕ → ℝ, (∀ l, a l < b l ∧ Icc (a l) (b l) ⊆ halfR e \ {0}) ∧
    ∀ x ∈ halfR e \ {0}, ∃ l, x ∈ Ioo (a l) (b l) := by
  classical
  obtain ⟨u, hu⟩ := exists_surjective_nat (ℚ × ℚ)
  let p : ℕ → ℝ × ℝ := fun l => if ((u l).1:ℝ) < (u l).2 ∧ Icc ((u l).1:ℝ) (u l).2 ⊆ halfR e \ {0} then ((u l).1, (u l).2)
    else (1, 2)
  refine ⟨fun l => (p l).1, fun l => (p l).2, fun l => ?_, fun x hx => ?_⟩
  · simp only [p]
    split_ifs with h
    · exact h
    · refine ⟨one_lt_two, fun x hx => ⟨?_, (zero_lt_one.trans_le hx.1).ne'⟩⟩
      cases e with
      | per _ _ => trivial
      | op _ _ => exact zero_lt_one.trans_le hx.1
  · obtain ⟨q, h1, h2, h3⟩ := rat_interval ((halfR_open e).sdiff isClosed_singleton) hx
    obtain ⟨l, rfl⟩ := hu q
    refine ⟨l, ?_⟩
    simp only [p]
    rw [ite_eq_left ⟨h1.trans h2, h3⟩]
    exact ⟨h1, h2⟩

/-! ### The circle -/

/-- The open intervals of centres on ℝ/2πℤ whose closure lies in G and avoids 0 and π. -/
def pieceC (e : Ends) : Set (Set Circ) := {J | ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) ∧
  (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC e ∧ J = (fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂}

theorem circ_inj_Ioo {x y : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hy : y ∈ Ioo 0 (2 * π)) (h : (x : Circ) = y) : x = y := by
  have h1 := AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * π) (a := 0) (hp := ⟨Real.two_pi_pos⟩) (x := x) (y := y)
    ⟨hx.1.le, by rw [zero_add]; exact hx.2⟩ ⟨hy.1.le, by rw [zero_add]; exact hy.2⟩
  exact h1.1 h

/-- A representative in (0,2π) of a point of the circle, in (0,π) for the points of G with open ends. -/
theorem circ_rep (e : Ends) {q : Circ} (hq : q ∈ halfC e) (hq0 : q ≠ 0) :
    ∃ x : ℝ, x ∈ Ioo 0 (2 * π) ∧ (∀ gm gp, e = .op gm gp → x < π) ∧ (x : Circ) = q := by
  have hπ := Real.pi_pos
  cases e with
  | per _ _ =>
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0:ℝ) (0 + 2 * π), (x : Circ) = q := by
      have : q ∈ (fun x : ℝ => (x : Circ)) '' Ico (0:ℝ) (0 + 2 * π) := by
        have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
        rw [AddCircle.coe_image_Ico_eq]; trivial
      exact this
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h0 => hq0 ?_, by linarith [hx.2]⟩, fun _ _ h => (by cases h), rfl⟩
    rw [← h0]; simp
  | op _ _ =>
    obtain ⟨x, hx, rfl⟩ := hq
    exact ⟨x, ⟨hx.1, by linarith [hx.2]⟩, fun _ _ _ => hx.2, rfl⟩

theorem exhausts_circle {ι : Type*} {len : ι → ℕ} {ρ : ι → Circ → ℝ} (e : Ends) (hD : Dn volume len ρ) :
    Exhausts volume len ρ (halfC e) (pieceC e) := by
  have hπ := Real.pi_pos
  refine exhausts_of hD (halfC_open e) fun δ hδ => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (π / δ)
  let h : ℕ → ℝ := fun m => π / (m + M + 1)
  have hh : ∀ m, 0 < h m := fun m => by positivity
  have hh1 : ∀ m, h m ≤ δ := fun m => by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hM
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hh2 : Tendsto h atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hhπ : ∀ m : ℕ, ((m + M + 1 : ℕ) : ℤ) * h m = π := fun m => by
    simp only [h]; push_cast; field_simp
  let C : ℕ → ℤ → Prop := fun m k => (0 < (k:ℝ) * h m ∧ (k + 1) * h m < π ∨ π < k * h m ∧ (k + 1) * h m < 2 * π) ∧
    (fun x : ℝ => (x : Circ)) '' Icc (k * h m) ((k + 1) * h m) ⊆ halfC e
  have hC : ∀ m k, C m k → Ioo (k * h m) ((k + 1) * h m) ⊆ Ioo 0 (2 * π) := fun m k hk => by
    rcases hk.1 with h1 | h1
    · exact Ioo_subset_Ioo h1.1.le (by linarith)
    · exact Ioo_subset_Ioo (by linarith) h1.2.le
  refine ⟨fun m => {k | C m k}, fun m k => (fun x : ℝ => (x : Circ)) '' Ioo (k * h m) ((k + 1) * h m),
    fun m k => (((k + 1/2) * h m : ℝ) : Circ),
    fun m k hk => ⟨⟨_, _, ?_, hk.1, hk.2, rfl⟩, QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo,
      (image_mono Ioo_subset_Icc_self).trans hk.2, ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩, fun m k hk k' hk' hkk => ?_, ?_⟩
  · nlinarith [hh m]
  · nlinarith [hh m]
  · nlinarith [hh m]
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : dist (x : Circ) (((k + 1/2) * h m : ℝ) : Circ) ≤ |x - (k + 1/2) * h m| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    refine h1.trans ?_
    rw [abs_le]
    constructor <;> nlinarith [hh m, hh1 m, hx.1, hx.2]
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl := circ_inj_Ioo (hC m k' hk' hy) (hC m k hk hx) hxy
    exact grid_disjoint (hh m) hkk hx hy
  · have h1 : (⋃ m : ℕ, ⋃ k : ℤ, ({(((k:ℝ) * h m : ℝ) : Circ)} : Set Circ)).Countable :=
      countable_iUnion fun m => countable_iUnion fun k => countable_singleton _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h1.measure_zero volume)] with q hq hqG
    have hq1 : ∀ m (k : ℤ), q ≠ (((k:ℝ) * h m : ℝ) : Circ) := fun m k h => hq (mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨k, h⟩⟩)
    -- a representative in (0,2π), inside (0,π) for open ends
    obtain ⟨x, hx, hxe, rfl⟩ := circ_rep e hqG fun h => hq1 0 0 (by rw [h]; simp)
    have hx1 : ∀ m (k : ℤ), x ≠ k * h m := fun m k h => hq1 m k (by rw [h])
    have hxπ : x ≠ π := fun h' => hx1 0 ((0 + M + 1 : ℕ) : ℤ) (by rw [h', hhπ 0])
    have hpos : 0 < min (min x (2 * π - x)) |x - π| :=
      lt_min (lt_min hx.1 (by linarith [hx.2])) (abs_pos.2 (sub_ne_zero.2 hxπ))
    filter_upwards [hh2.eventually (gt_mem_nhds hpos)] with m hm
    obtain ⟨hm1, hm3⟩ := lt_min_iff.1 hm
    obtain ⟨hm1, hm2⟩ := lt_min_iff.1 hm1
    obtain ⟨g1, g2⟩ := grid (hh m) (hx1 m)
    have g3 : (0:ℝ) < ⌊x / h m⌋ * h m := by nlinarith
    have g4 : ((⌊x / h m⌋:ℝ) + 1) * h m < 2 * π := by nlinarith
    refine ⟨⌊x / h m⌋, ⟨?_, ?_⟩, ⟨x, ⟨g1, g2⟩, rfl⟩⟩
    · rcases lt_or_gt_of_ne hxπ with h0 | h0
      · rw [abs_of_neg (by linarith)] at hm3
        exact Or.inl ⟨g3, by nlinarith⟩
      · rw [abs_of_pos (by linarith)] at hm3
        exact Or.inr ⟨by nlinarith, g4⟩
    · cases e with
      | per _ _ => exact subset_univ _
      | op gm gp =>
        have h0 := hxe gm gp rfl
        rw [abs_of_neg (by linarith)] at hm3
        exact image_mono fun y hy => ⟨by linarith [hy.1], by nlinarith [hy.2]⟩

/-- **A sequence of compact intervals in G∖{0,π}** whose interiors cover it. -/
theorem intervals_circle (e : Ends) : ∃ a b : ℕ → ℝ, (∀ l, a l < b l ∧ (0 < a l ∧ b l < π ∨ π < a l ∧ b l < 2 * π) ∧
      (fun x : ℝ => (x : Circ)) '' Icc (a l) (b l) ⊆ halfC e) ∧
    ∀ q ∈ halfC e \ {0, ((π:ℝ) : Circ)}, ∃ l, q ∈ (fun x : ℝ => (x : Circ)) '' Ioo (a l) (b l) := by
  classical
  have hπ : (2:ℝ) ≤ π := Real.two_le_pi
  have hco : Continuous fun x : ℝ => (x : Circ) := AddCircle.continuous_mk' _
  let V : Set ℝ := (Ioo 0 π ∪ Ioo π (2 * π)) ∩ (fun x : ℝ => (x : Circ)) ⁻¹' halfC e
  have hV : IsOpen V := (isOpen_Ioo.union isOpen_Ioo).inter ((halfC_open e).preimage hco)
  have hV1 : ∀ {p q : ℝ}, p < q → Icc p q ⊆ V → (0 < p ∧ q < π ∨ π < p ∧ q < 2 * π) ∧
      (fun x : ℝ => (x : Circ)) '' Icc p q ⊆ halfC e := fun {p q} hpq h => by
    refine ⟨?_, image_subset_iff.2 fun x hx => (h hx).2⟩
    rcases (h (left_mem_Icc.2 hpq.le)).1 with h1 | h1 <;> rcases (h (right_mem_Icc.2 hpq.le)).1 with h2 | h2
    · exact Or.inl ⟨h1.1, h2.2⟩
    · rcases (h (show π ∈ Icc p q from ⟨h1.2.le, h2.1.le⟩)).1 with h3 | h3
      · exact absurd h3.2 (lt_irrefl _)
      · exact absurd h3.1 (lt_irrefl _)
    · linarith [h1.1, h2.2]
    · exact Or.inr ⟨h1.1, h2.2⟩
  have h12 : Icc (1/2:ℝ) 1 ⊆ V := fun x hx => by
    have h0 : x ∈ Ioo 0 π := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨Or.inl h0, ?_⟩
    cases e with
    | per _ _ => trivial
    | op _ _ => exact ⟨x, h0, rfl⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat (ℚ × ℚ)
  let p : ℕ → ℝ × ℝ := fun l => if ((u l).1:ℝ) < (u l).2 ∧ Icc ((u l).1:ℝ) (u l).2 ⊆ V then ((u l).1, (u l).2)
    else (1/2, 1)
  refine ⟨fun l => (p l).1, fun l => (p l).2, fun l => ?_, fun q hq => ?_⟩
  · simp only [p]
    split_ifs with h
    · exact ⟨h.1, hV1 h.1 h.2⟩
    · exact ⟨by norm_num, hV1 (by norm_num) h12⟩
  · obtain ⟨x, hx, -, rfl⟩ := circ_rep e hq.1 fun h => hq.2 (Or.inl h)
    have hxπ : x ≠ π := fun h => hq.2 (Or.inr (by rw [h]; rfl))
    have hxV : x ∈ V := by
      refine ⟨?_, hq.1⟩
      rcases lt_or_gt_of_ne hxπ with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨h, hx.2⟩
    obtain ⟨q, h1, h2, h3⟩ := rat_interval hV hxV
    obtain ⟨l, rfl⟩ := hu q
    refine ⟨l, x, ?_, rfl⟩
    simp only [p]
    rw [ite_eq_left ⟨h1.trans h2, h3⟩]
    exact ⟨h1, h2⟩

#print axioms exhausts_line
#print axioms exhausts_circle
#print axioms intervals_line
#print axioms intervals_circle
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
