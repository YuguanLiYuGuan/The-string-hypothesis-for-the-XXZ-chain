import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
Two statements on analytic functions of one real variable, used to pass from a neighbourhood of every point to an interval.

* `continuation`: S is an open interval and V(t), t ∈ S, are nonempty sets that near every point y of S consist of the values of
  finitely many functions analytic at y.  Then there is an analytic function f on S with f(t) ∈ V(t).  Proof: near a point x of S
  one of the functions is chosen.  The points y for which it continues, with values in V, to an open interval that contains x and
  y form an open and closed subset of S: near a limit point y the continuation agrees with one of the finitely many functions, by
  the identity theorem.  The continuations to different intervals agree on the intersections.
* `removable`: if f agrees near every point y of S, except possibly at y, with a function analytic at y, then there is an analytic
  function on S with this property, namely t ↦ lim f(s), s → t, s ≠ t.
-/

noncomputable section
open Filter Topology Set

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rel

/-- **Continuation along an interval**: if near every point the sets V(t) ≠ ∅ consist of the values of finitely many analytic
functions, then there is an analytic function on S with values in V(t). -/
theorem continuation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {S : Set ℝ} (ho : IsOpen S)
    (hc : IsPreconnected S) (hs : S.Nonempty) (V : ℝ → Set F) (hne : ∀ y ∈ S, (V y).Nonempty)
    (hV : ∀ y ∈ S, ∃ (n : ℕ) (a : Fin n → ℝ → F), (∀ i, AnalyticAt ℝ (a i) y) ∧ ∀ᶠ t in 𝓝 y, ∀ z, z ∈ V t ↔ ∃ i, z = a i t) :
    ∃ f : ℝ → F, AnalyticOnNhd ℝ f S ∧ ∀ t ∈ S, f t ∈ V t := by
  obtain ⟨x, hx⟩ := hs
  -- a branch on an open interval around x
  have hstart : ∃ g₀ : ℝ → F, AnalyticAt ℝ g₀ x ∧ ∀ᶠ t in 𝓝 x, g₀ t ∈ V t := by
    obtain ⟨n, a, ha, h⟩ := hV x hx
    obtain ⟨z, hz⟩ := hne x hx
    obtain ⟨i, -⟩ := (h.self_of_nhds z).1 hz
    exact ⟨a i, ha i, h.mono fun t ht => (ht _).2 ⟨i, rfl⟩⟩
  obtain ⟨g₀, hg₀, hg₁⟩ := hstart
  let G : Set ℝ := {y | ∃ I ⊆ S, IsOpen I ∧ IsPreconnected I ∧ x ∈ I ∧ y ∈ I ∧
    ∃ g : ℝ → F, AnalyticOnNhd ℝ g I ∧ (∀ t ∈ I, g t ∈ V t) ∧ g =ᶠ[𝓝 x] g₀}
  have hball : ∀ y ∈ S, ∀ p : ℝ → Prop, (∀ᶠ t in 𝓝 y, p t) → ∃ I ⊆ S, IsOpen I ∧ IsPreconnected I ∧ y ∈ I ∧ ∀ t ∈ I, p t := by
    intro y hy p hp
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hp.and (ho.mem_nhds hy))
    exact ⟨Metric.ball y r, fun t ht => (h t ht).2, Metric.isOpen_ball, (convex_ball y r).isPreconnected,
      Metric.mem_ball_self hr, fun t ht => (h t ht).1⟩
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun y ⟨I, h1, h2, h3, h4, h5, h6⟩ => ?_
    exact mem_of_superset (h2.mem_nhds h5) fun z hz => ⟨I, h1, h2, h3, h4, hz, h6⟩
  have hxG : x ∈ G := by
    obtain ⟨I, h1, h2, h3, h4, h5⟩ := hball x hx _ (hg₀.eventually_analyticAt.and hg₁)
    exact ⟨I, h1, h2, h3, h4, h4, g₀, fun t ht => (h5 t ht).1, fun t ht => (h5 t ht).2, EventuallyEq.rfl⟩
  have hSG : S ⊆ G := by
    refine hc.subset_of_closure_inter_subset hGo ⟨x, hx, hxG⟩ ?_
    rintro y ⟨hy, hyS⟩
    obtain ⟨n, a, ha, h⟩ := hV y hyS
    obtain ⟨K, k1, k2, k3, k4, k5⟩ := hball y hyS _ ((eventually_all.2 fun i => (ha i).eventually_analyticAt).and h)
    obtain ⟨y', hy', I, h1, h2, h3, h4, h5, g, g1, g2, g3⟩ := mem_closure_iff_nhds.1 hy K (k2.mem_nhds k4)
    -- one of the branches near y continues g
    obtain ⟨i, hi⟩ : ∃ i, g =ᶠ[𝓝 y'] a i := by
      by_contra! hcon
      have h6 : ∀ᶠ t in 𝓝[≠] y', ∀ i, g t ≠ a i t := eventually_all.2 fun i =>
        ((g1 y' h5).eventually_eq_or_eventually_ne ((k5 y' hy').1 i)).resolve_left (hcon i)
      have h7 : ∀ᶠ t in 𝓝[≠] y', t ∈ I ∩ K := mem_nhdsWithin_of_mem_nhds ((h2.inter k2).mem_nhds ⟨h5, hy'⟩)
      obtain ⟨t, h8, h9⟩ := (h6.and h7).exists
      obtain ⟨i, hi⟩ := ((k5 t h9.2).2 _).1 (g2 t h9.1)
      exact h8 i hi
    have hIK : EqOn g (a i) (I ∩ K) := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun t ht => g1 t ht.1) (fun t ht => (k5 t ht.2).1 i) ?_
        ⟨h5, hy'⟩ hi
      exact (h3.ordConnected.inter k3.ordConnected).isPreconnected
    classical
    let f : ℝ → F := fun t => if t ∈ I then g t else a i t
    have f1 : ∀ t ∈ I, f t = g t := fun t ht => ite_eq_left ht
    have f2 : ∀ t ∈ K, f t = a i t := fun t ht => by
      by_cases h : t ∈ I
      · rw [f1 t h, hIK ⟨h, ht⟩]
      · exact ite_eq_right h
    refine ⟨I ∪ K, union_subset h1 k1, h2.union k2, h3.union y' h5 hy' k3, Or.inl h4, Or.inr k4, f, ?_, ?_, ?_⟩
    · rintro t (ht | ht)
      · exact (g1 t ht).congr (mem_of_superset (h2.mem_nhds ht) fun s hs => (f1 s hs).symm)
      · exact ((k5 t ht).1 i).congr (mem_of_superset (k2.mem_nhds ht) fun s hs => (f2 s hs).symm)
    · rintro t (ht | ht)
      · rw [f1 t ht]; exact g2 t ht
      · rw [f2 t ht]; exact ((k5 t ht).2 _).2 ⟨i, rfl⟩
    · exact EventuallyEq.trans (mem_of_superset (h2.mem_nhds h4) f1) g3
  have hall : ∀ y ∈ S, ∃ I ⊆ S, IsOpen I ∧ IsPreconnected I ∧ x ∈ I ∧ y ∈ I ∧
    ∃ g : ℝ → F, AnalyticOnNhd ℝ g I ∧ (∀ t ∈ I, g t ∈ V t) ∧ g =ᶠ[𝓝 x] g₀ := fun y hy => hSG hy
  choose! I i1 i2 i3 i4 i5 g g1 g2 g3 using hall
  have hg : ∀ y ∈ S, ∀ t ∈ I y, g t t = g y t := by
    intro y hy t ht
    have htS := i1 y hy ht
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := I t ∩ I y) (f := g t) (g := g y)
      (fun s hs => g1 t htS s hs.1) (fun s hs => g1 y hy s hs.2)
      ((i3 t htS).ordConnected.inter (i3 y hy).ordConnected).isPreconnected ⟨i4 t htS, i4 y hy⟩
      ((g3 t htS).trans (g3 y hy).symm) ⟨i5 t htS, ht⟩
  refine ⟨fun t => g t t, fun y hy => ?_, fun t ht => g2 t ht t (i5 t ht)⟩
  exact (g1 y hy y (i5 y hy)).congr (mem_of_superset ((i2 y hy).mem_nhds (i5 y hy)) fun t ht => (hg y hy t ht).symm)

/-- **Removable points**: a function that agrees near every y ∈ S, except at y, with a function analytic at y agrees in the same
sense with one analytic function on S. -/
theorem removable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {S : Set ℝ} {f : ℝ → F}
    (h : ∀ y ∈ S, ∃ g : ℝ → F, AnalyticAt ℝ g y ∧ ∀ᶠ t in 𝓝[≠] y, f t = g t) :
    ∃ g : ℝ → F, AnalyticOnNhd ℝ g S ∧ ∀ y ∈ S, ∀ᶠ t in 𝓝[≠] y, f t = g t := by
  have : Nonempty F := ⟨0⟩
  have key : ∀ y ∈ S, ∀ g : ℝ → F, AnalyticAt ℝ g y → (∀ᶠ t in 𝓝[≠] y, f t = g t) →
      ∀ᶠ t in 𝓝 y, g t = limUnder (𝓝[≠] t) f := by
    intro y hy g hg hf
    have h1 : ∀ᶠ t in 𝓝 y, ∀ᶠ s in 𝓝[≠] t, f s = g s := by
      filter_upwards [eventually_nhdsWithin_iff.1 (eventually_nhdsNE_eventually_nhds_iff.2 hf)] with t ht
      by_cases hty : t = y
      · rwa [hty]
      · exact (ht hty).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, hg.eventually_analyticAt] with t ht hgt
    refine (Tendsto.limUnder_eq ?_).symm
    exact (hgt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (ht.mono fun s hs => hs.symm)
  refine ⟨fun t => limUnder (𝓝[≠] t) f, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨g, hg, hf⟩ := h y hy
    exact hg.congr (key y hy g hg hf)
  · obtain ⟨g, hg, hf⟩ := h y hy
    filter_upwards [hf, (key y hy g hg hf).filter_mono nhdsWithin_le_nhds] with t h1 h2
    rw [h1, h2]

#print axioms continuation
#print axioms removable
end XXZ.AnnalsGibbs.TBA.Bridge.Rel
end
