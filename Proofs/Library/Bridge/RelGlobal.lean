import Bridge.RelFrame
import Bridge.RelGlue
import Bridge.RelAvoid

/-!
Rellich's theorem for an analytic family A(t) of normal operators on a finite-dimensional complex Hilbert space, t in an open
interval S.

* `eigenprojection`: for an analytic eigenvalue z the projections on the eigenspaces of A(t) for z(t), inside the range of an
  analytic family of projections P(t) that commutes with A(t), agree outside a discrete set with one analytic family Q(t) ≠ 0 of
  projections on S; Q(t) is the limit of the projections at s ≠ t, s → t.
* `global_step`: if P(t) ≠ 0 on S, its range contains an analytic unit eigenvector of A on S.  The eigenvalue z comes from
  `continuation`, the eigenvector is Q(t)e/‖Q(t)e‖ for a constant vector e with Q(t)e ≠ 0 for all t ∈ S (`avoid`).
* `global_frames`: the analytic orthonormal frame of eigenvectors on S, by `frames`.
-/

noncomputable section
open Filter Topology Set
open InnerProductSpace (rankOne)
open scoped InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
  {S : Set ℝ} {A P : ℝ → E →L[ℂ] E}

omit [FiniteDimensional ℂ E] in
/-- An analytic family of projections on an interval that vanishes at one point vanishes. -/
theorem vanish_all (ho : IsOpen S) (hc : IsPreconnected S) (hP : AnalyticOnNhd ℝ P S) (hp : ∀ t ∈ S, IsStarProjection (P t))
    {x : ℝ} (hx : x ∈ S) (h0 : P x = 0) : ∀ t ∈ S, P t = 0 :=
  hP.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx
    (vanish (hP x hx).continuousAt (mem_of_superset (ho.mem_nhds hx) hp) h0)

/-- The projection Q on a nonzero eigenspace `part B R z` satisfies RQ = Q, BQ = zQ and Q ≠ 0. -/
theorem part_facts {B R : E →L[ℂ] E} {z : ℂ} (h : part B R z ≠ ⊥) :
    IsStarProjection (part B R z).starProjection ∧ R * (part B R z).starProjection = (part B R z).starProjection ∧
      B * (part B R z).starProjection = z • (part B R z).starProjection ∧ (part B R z).starProjection ≠ 0 := by
  have hv : ∀ v, (part B R z).starProjection v ∈ part B R z := fun v => Submodule.starProjection_apply_mem _ v
  refine ⟨isStarProjection_starProjection, ContinuousLinearMap.ext fun v => (hv v).1, ContinuousLinearMap.ext fun v => (hv v).2,
    fun h0 => ?_⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact hv0 (by rw [← Submodule.starProjection_eq_self_iff.2 hv, h0]; rfl)

/-- **The eigenspaces of an analytic eigenvalue z**: outside a discrete set the projections on them agree with one analytic family
of projections on S. -/
theorem eigenprojection (ho : IsOpen S) (hA : AnalyticOnNhd ℝ A S) (hn : ∀ t ∈ S, IsStarNormal (A t))
    (hP : AnalyticOnNhd ℝ P S) (hp : ∀ t ∈ S, IsStarProjection (P t) ∧ Commute (A t) (P t)) {z : ℝ → ℂ}
    (hz : AnalyticOnNhd ℝ z S) (hz' : ∀ t ∈ S, part (A t) (P t) (z t) ≠ ⊥) :
    ∃ Q : ℝ → E →L[ℂ] E, AnalyticOnNhd ℝ Q S ∧
      ∀ t ∈ S, IsStarProjection (Q t) ∧ P t * Q t = Q t ∧ A t * Q t = z t • Q t ∧ Q t ≠ 0 := by
  have near : ∀ {p : ℝ → Prop}, (∀ t ∈ S, p t) → ∀ y ∈ S, ∀ᶠ t in 𝓝 y, p t := fun h y hy =>
    mem_of_superset (ho.mem_nhds hy) h
  obtain ⟨Q, hQ, h1⟩ := removable (S := S) (f := fun t => (part (A t) (P t) (z t)).starProjection)
    (fun y hy => local_part (hA y hy) (near hn y hy) (hP y hy) (near hp y hy) (hz y hy))
  have h2 : ∀ y ∈ S, ∀ᶠ t in 𝓝[≠] y,
      IsStarProjection (Q t) ∧ P t * Q t = Q t ∧ A t * Q t = z t • Q t ∧ Q t ≠ 0 := by
    intro y hy
    filter_upwards [h1 y hy, (near hz' y hy).filter_mono nhdsWithin_le_nhds] with t ht h3
    rw [← ht]
    exact part_facts h3
  have q1 : ∀ y ∈ S, IsStarProjection (Q y) := fun y hy =>
    have hq := (hQ y hy).continuousAt
    ⟨(fill (hq.mul hq) hq ((h2 y hy).mono fun t ht => ht.1.isIdempotentElem)).self_of_nhds,
      (fill hq.star hq ((h2 y hy).mono fun t ht => ht.1.isSelfAdjoint)).self_of_nhds⟩
  refine ⟨Q, hQ, fun y hy => ⟨q1 y hy, ?_, ?_, fun h => ?_⟩⟩
  · exact (fill ((hP y hy).continuousAt.mul (hQ y hy).continuousAt) (hQ y hy).continuousAt
      ((h2 y hy).mono fun t ht => ht.2.1)).self_of_nhds
  · exact (fill ((hA y hy).continuousAt.mul (hQ y hy).continuousAt) ((hz y hy).continuousAt.smul (hQ y hy).continuousAt)
      ((h2 y hy).mono fun t ht => ht.2.2.1)).self_of_nhds
  · have h3 := vanish (hQ y hy).continuousAt (near q1 y hy) h
    obtain ⟨t, ht, h4⟩ := ((h2 y hy).and (h3.filter_mono nhdsWithin_le_nhds)).exists
    exact ht.2.2.2 h4

/-- **The global step**: a nonzero analytic family of projections on S that commutes with A contains an analytic unit eigenvector
of A on S. -/
theorem global_step (ho : IsOpen S) (hc : IsPreconnected S) (hs : S.Nonempty)
    (hA : AnalyticOnNhd ℝ A S) (hn : ∀ t ∈ S, IsStarNormal (A t)) (hP : AnalyticOnNhd ℝ P S)
    (hp : ∀ t ∈ S, IsStarProjection (P t) ∧ Commute (A t) (P t)) (h0 : ∀ t ∈ S, P t ≠ 0) :
    ∃ (w : ℝ → E) (a : ℝ → ℂ), AnalyticOnNhd ℝ w S ∧ AnalyticOnNhd ℝ a S ∧
      ∀ t ∈ S, ‖w t‖ = 1 ∧ P t (w t) = w t ∧ A t (w t) = a t • w t := by
  have near : ∀ {p : ℝ → Prop}, (∀ t ∈ S, p t) → ∀ y ∈ S, ∀ᶠ t in 𝓝 y, p t := fun h y hy =>
    mem_of_superset (ho.mem_nhds hy) h
  obtain ⟨z, hz, hz'⟩ := continuation ho hc hs (fun t => {z | part (A t) (P t) z ≠ ⊥}) (fun y hy => by
      obtain ⟨w, a, -, -, h⟩ := local_step (hA y hy) (near hn y hy) (hP y hy) (near hp y hy) (h0 y hy)
      obtain ⟨h1, h2⟩ := h.self_of_nhds
      refine ⟨a y, fun h3 => ?_⟩
      have h4 : w y ∈ part (A y) (P y) (a y) := h2
      rw [h3, Submodule.mem_bot] at h4
      rw [h4, norm_zero] at h1
      exact zero_ne_one h1)
    (fun y hy => local_values (hA y hy) (near hn y hy) (hP y hy) (near hp y hy))
  obtain ⟨Q, hQ, hq⟩ := eigenprojection ho hA hn hP hp hz hz'
  obtain ⟨e, he⟩ := avoid ho hQ (fun t ht => (hq t ht).1.isIdempotentElem) fun t ht => (hq t ht).2.2.2
  refine ⟨fun t => (‖Q t e‖⁻¹:ℝ) • Q t e, z, fun t ht =>
    analytic_normalize (analytic_apply (hQ t ht) analyticAt_const) (he t ht), hz, fun t ht => ⟨normalize_norm (he t ht), ?_, ?_⟩⟩
  · have h : P t (Q t e) = Q t e := congrArg (fun T : E →L[ℂ] E => T e) (hq t ht).2.1
    simp only
    rw [← Complex.coe_smul, map_smul, h]
  · have h : A t (Q t e) = z t • Q t e := congrArg (fun T : E →L[ℂ] E => T e) (hq t ht).2.2.1
    simp only
    rw [← Complex.coe_smul, map_smul, h, smul_comm]

/-- **Rellich's theorem for operators**: an analytic family of normal operators on an open interval has an analytic orthonormal
frame of eigenvectors with analytic eigenvalues. -/
theorem global_frames (ho : IsOpen S) (hc : IsPreconnected S) (hs : S.Nonempty)
    (hA : AnalyticOnNhd ℝ A S) (hn : ∀ t ∈ S, IsStarNormal (A t)) :
    ∃ (n : ℕ) (w : Fin n → ℝ → E) (a : Fin n → ℝ → ℂ), (∀ i, AnalyticOnNhd ℝ (w i) S ∧ AnalyticOnNhd ℝ (a i) S) ∧
      ∀ t ∈ S, Orthonormal ℂ (fun i => w i t) ∧ (∀ i, A t (w i t) = a i t • w i t) ∧
        (1 : E →L[ℂ] E) = ∑ i, rankOne ℂ (w i t) (w i t) := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨n, w, a, h1, h2⟩ := frames (T := S) (l := 𝓟 S) (x := x) (A := A) ((pure_le_principal x).2 hx)
    (eventually_principal.2 hn)
    (fun P hP hp h0 => eventually_principal.2 (vanish_all ho hc hP (eventually_principal.1 hp) hx h0))
    (fun P hP hp h0 => by
      have hp' := eventually_principal.1 hp
      obtain ⟨w, a, h1, h2, h3⟩ := global_step ho hc ⟨x, hx⟩ hA hn hP hp' fun t ht h => h0
        (vanish_all ho hc hP (fun t ht => (hp' t ht).1) ht h x hx)
      exact ⟨w, a, h1, h2, eventually_principal.2 h3⟩)
    _ (fun _ => 1) rfl (fun _ _ => analyticAt_const) (eventually_principal.2 fun _ _ => ⟨.one _, Commute.one_right _⟩)
  exact ⟨n, w, a, h1, eventually_principal.1 h2⟩

#print axioms eigenprojection
#print axioms global_step
#print axioms global_frames
end XXZ.AnnalsGibbs.TBA.Bridge.Rel
end
