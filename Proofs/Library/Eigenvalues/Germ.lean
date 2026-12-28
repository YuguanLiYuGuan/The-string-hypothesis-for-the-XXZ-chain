import Mathlib
import XXZ.Step36Pencil

/-! Step 36, general part 8. Root families: uniqueness and gluing.

* `RealFamily.unique` (Lemma U of `axis_route.md`): two analytic root families of a pencil at
  the same real point differ by a permutation of the index set. The proof uses the identity
  theorem at one point of a punctured neighbourhood where distinct germs take distinct values.
* `exists_family_Icc` (Lemma Glob): if every real point has a root family, then every compact
  interval has one family that serves all its points. Local families are glued with Lemma U;
  the passage from local to global is the continuous induction principle on an interval.

Nothing here refers to the XXZ chain. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Pencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two families with the same product `∏ (X - f i)` differ by a permutation. -/
theorem exists_perm_of_prod_eq {R : Type*} [CommRing R] [IsDomain R] {f g : ι → R}
    (h : ∏ i, (X - C (f i)) = ∏ i, (X - C (g i))) :
    ∃ π : Equiv.Perm ι, ∀ i, f i = g (π i) := by
  classical
  have key : ∀ k : ι → R, (∏ i, (X - C (k i))).roots = (univ : Finset ι).val.map k := by
    intro k
    have e : ∏ i, (X - C (k i)) =
        (((univ : Finset ι).val.map k).map fun a => X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [e, roots_multiset_prod_X_sub_C]
  have hm : (univ : Finset ι).val.map f = (univ : Finset ι).val.map g := by
    rw [← key f, h, key g]
  have hc : ∀ c : R, Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
    intro c
    have h1 := congrArg (Multiset.count c) hm
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, Finset.filter_val, eq_comm] using h1
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun i =>
    (Equiv.ofFiberEquiv_map _ i).symm⟩

/-- The number of indices with a property does not change under a permutation. -/
theorem card_filter_perm (π : Equiv.Perm ι) (p : ι → Prop) [DecidablePred p] :
    (univ.filter fun i => p (π i)).card = (univ.filter p).card := by
  refine Finset.card_nbij' (fun i => π i) (fun k => π.symm k) ?_ ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro k hk
    simpa using hk
  · intro i _
    simp
  · intro k _
    simp

variable {A B : Matrix ι ι ℂ}

/-- A root family at a point is a root family at all nearby points. -/
theorem RealFamily.eventually {c : ℝ} {μ : ι → ℝ → ℝ} (hμ : RealFamily A B c μ) :
    ∀ᶠ t in 𝓝 c, RealFamily A B t μ := by
  have h1 : ∀ᶠ t in 𝓝 c, ∀ i, AnalyticAt ℝ (μ i) t :=
    eventually_all.mpr fun i => (hμ.analytic i).eventually_analyticAt
  filter_upwards [h1, hμ.roots.eventually_nhds] with t ht1 ht2
  exact ⟨ht1, ht2⟩

/-- Being a root family depends only on the germs. -/
theorem RealFamily.congr {c : ℝ} {μ ν : ι → ℝ → ℝ} (hμ : RealFamily A B c μ)
    (h : ∀ i, ν i =ᶠ[𝓝 c] μ i) : RealFamily A B c ν := by
  refine ⟨fun i => (hμ.analytic i).congr (h i).symm, ?_⟩
  filter_upwards [hμ.roots, eventually_all.mpr h] with t ht1 ht2
  rw [ht1]
  exact prod_congr rfl fun i _ => by rw [ht2 i]

theorem RealFamily.perm {c : ℝ} {μ : ι → ℝ → ℝ} (hμ : RealFamily A B c μ)
    (π : Equiv.Perm ι) : RealFamily A B c fun i => μ (π i) := by
  refine ⟨fun i => hμ.analytic (π i), ?_⟩
  filter_upwards [hμ.roots] with t ht
  rw [ht]
  exact (Equiv.prod_comp π fun i => X - C ((μ i t : ℝ) : ℂ)).symm

/-- **Lemma U.** Two analytic root families at the same real point differ by a permutation. -/
theorem RealFamily.unique {c : ℝ} {μ ν : ι → ℝ → ℝ} (hμ : RealFamily A B c μ)
    (hν : RealFamily A B c ν) : ∃ π : Equiv.Perm ι, ∀ i, μ i =ᶠ[𝓝 c] ν (π i) := by
  have h1 : ∀ᶠ t in 𝓝[≠] c, ∀ i k, μ i t = ν k t → μ i =ᶠ[𝓝 c] ν k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    rcases (hμ.analytic i).eventually_eq_or_eventually_ne (hν.analytic k) with h | h
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [h] with t ht heq
      exact absurd heq ht
  have h2 : ∀ᶠ t in 𝓝[≠] c,
      ∏ i, (X - C ((μ i t : ℝ) : ℂ)) = ∏ i, (X - C ((ν i t : ℝ) : ℂ)) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hμ.roots,
      eventually_nhdsWithin_of_eventually_nhds hν.roots] with t h3 h4
    rw [← h3, h4]
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  obtain ⟨π, hπ⟩ := exists_perm_of_prod_eq ht2
  exact ⟨π, fun i => ht1 i (π i) (Complex.ofReal_injective (hπ i))⟩

/-- Slopes of two root families at the same point: the same numbers up to a permutation. -/
theorem RealFamily.deriv_perm {c : ℝ} {μ ν : ι → ℝ → ℝ} (hμ : RealFamily A B c μ)
    (hν : RealFamily A B c ν) :
    ∃ π : Equiv.Perm ι, ∀ i, μ i c = ν (π i) c ∧ deriv (μ i) c = deriv (ν (π i)) c := by
  obtain ⟨π, hπ⟩ := hμ.unique hν
  exact ⟨π, fun i => ⟨(hπ i).self_of_nhds, (hπ i).deriv_eq⟩⟩

/-- Gluing two families along a common point. -/
theorem glue_family {a c b : ℝ} {E₁ E₂ : ι → ℝ → ℝ}
    (h₁ : ∀ t ∈ Set.Icc a c, RealFamily A B t E₁) (h₂ : ∀ t ∈ Set.Icc c b, RealFamily A B t E₂)
    (hac : a ≤ c) (hcb : c ≤ b) :
    ∃ E : ι → ℝ → ℝ, ∀ t ∈ Set.Icc a b, RealFamily A B t E := by
  obtain ⟨π, hπ⟩ := (h₁ c ⟨hac, le_rfl⟩).unique (h₂ c ⟨le_rfl, hcb⟩)
  refine ⟨fun i t => if t ≤ c then E₁ i t else E₂ (π i) t, fun t ht => ?_⟩
  rcases lt_trichotomy t c with hlt | heq | hgt
  · refine (h₁ t ⟨ht.1, hlt.le⟩).congr fun i => ?_
    filter_upwards [Iio_mem_nhds hlt] with t' ht'
    exact if_pos (le_of_lt ht')
  · subst heq
    refine (h₁ t ⟨hac, le_rfl⟩).congr fun i => ?_
    filter_upwards [hπ i] with t' ht'
    by_cases h : t' ≤ t
    · exact if_pos h
    · rw [if_neg h]
      exact ht'.symm
  · refine ((h₂ t ⟨hgt.le, ht.2⟩).perm π).congr fun i => ?_
    filter_upwards [Ioi_mem_nhds hgt] with t' ht'
    exact if_neg (not_le.mpr ht')

/-- **Lemma Glob.** If every real point has an analytic root family, every compact interval
has a single family that is a root family at each of its points. -/
theorem exists_family_Icc (hloc : ∀ t : ℝ, ∃ μ : ι → ℝ → ℝ, RealFamily A B t μ) {a b : ℝ}
    (hab : a ≤ b) : ∃ E : ι → ℝ → ℝ, ∀ t ∈ Set.Icc a b, RealFamily A B t E := by
  -- around every point there is a family that serves a whole ball
  have hball : ∀ x : ℝ, ∃ ε > 0, ∃ μ : ι → ℝ → ℝ, ∀ t ∈ Metric.ball x ε, RealFamily A B t μ := by
    intro x
    obtain ⟨μ, hμ⟩ := hloc x
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp hμ.eventually
    exact ⟨ε, hε, μ, h⟩
  let s : Set ℝ := {x | ∃ E : ι → ℝ → ℝ, ∀ t ∈ Set.Icc a x, RealFamily A B t E}
  have hsub : Set.Icc a b ⊆ s := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · -- closed
      refine closure_subset_iff_isClosed.mp fun x hx => ?_
      have hxab : x ∈ Set.Icc a b :=
        closure_minimal Set.inter_subset_right isClosed_Icc hx
      obtain ⟨ε, hε, μ, hμ⟩ := hball x
      obtain ⟨y, hyball, ⟨E, hE⟩, hyab⟩ :=
        mem_closure_iff_nhds.mp hx _ (Metric.ball_mem_nhds x hε)
      refine ⟨?_, hxab⟩
      rcases le_or_gt x y with hxy | hyx
      · exact ⟨E, fun t ht => hE t ⟨ht.1, ht.2.trans hxy⟩⟩
      · refine glue_family hE (fun t ht => hμ t ?_) hyab.1 hyx.le
        rw [Metric.mem_ball, Real.dist_eq] at hyball ⊢
        rw [abs_lt] at hyball ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · -- the left end point
      obtain ⟨μ, hμ⟩ := hloc a
      refine ⟨μ, fun t ht => ?_⟩
      have : t = a := le_antisymm ht.2 ht.1
      rw [this]
      exact hμ
    · -- extension to the right
      rintro x ⟨⟨E, hE⟩, hxab⟩
      obtain ⟨ε, hε, μ, hμ⟩ := hball x
      refine mem_of_superset (Ioo_mem_nhdsGT (show x < x + ε by linarith)) fun y hy => ?_
      refine glue_family hE (fun t ht => hμ t ?_) hxab.1 hy.1.le
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2, hy.2]⟩
  exact hsub ⟨hab, le_rfl⟩

end XXZ.Pencil
