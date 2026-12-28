import Bridge.RelLocal
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
A constant vector that an analytic family of nonzero idempotents never annihilates.

Let Q(t) ≠ 0, t ∈ S ⊂ ℝ open, be an analytic family of idempotents on a complex space E of dimension N.  Near s ∈ S the kernel of
Q(t) is the image of the kernel of Q(s) under 1 - Q(t) (`kernel_near`), so the pairs (t, e) with Q(t)e = 0 form a set which is
locally the differentiable image of a subset of ℝ × ker Q(s).  Its Hausdorff dimension is at most 1 + 2(N-1) < 2N, and the same
holds for its projection {e : Q(t)e = 0 for some t ∈ S} to E.  Hence the complement of the latter is dense (`avoid`).
-/

noncomputable section
open Filter Topology Set Module

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For t near s the kernel of the idempotent Q(t) is the image of the kernel of Q(s) under 1 - Q(t). -/
theorem kernel_near {Q : ℝ → E →L[ℂ] E} {s : ℝ} (hc : ContinuousAt Q s) (hq : ∀ᶠ t in 𝓝 s, IsIdempotentElem (Q t)) :
    ∀ᶠ t in 𝓝 s, ∀ e, Q t e = 0 → ∃ w, Q s w = 0 ∧ (1 - Q t) w = e := by
  have hs := hq.self_of_nhds
  have hT : ContinuousAt (fun t => Q t * Q s + (1 - Q t) * (1 - Q s)) s :=
    (hc.mul continuousAt_const).add ((continuousAt_const.sub hc).mul continuousAt_const)
  have hu : ∀ᶠ t in 𝓝 s, IsUnit (Q t * Q s + (1 - Q t) * (1 - Q s)) := by
    refine hT.eventually_mem (Units.isOpen.mem_nhds ?_)
    simp [hs.eq, hs.one_sub.eq]
  filter_upwards [hu, hq] with t ⟨u, hu⟩ ht e he
  have h1 : (u : E →L[ℂ] E) * Q s = Q t * u := by
    calc _ = Q t * (Q s * Q s) + (1 - Q t) * (Q s - Q s * Q s) := by rw [hu]; noncomm_ring
      _ = Q t * Q t * Q s + (Q t - Q t * Q t) * (1 - Q s) := by rw [hs.eq, ht.eq]; simp
      _ = _ := by rw [hu]; noncomm_ring
  have h2 : ∀ v, (u : E →L[ℂ] E) ((↑u⁻¹ : E →L[ℂ] E) v) = v := fun v => congrArg (fun T : E →L[ℂ] E => T v) u.mul_inv
  have h3 : ∀ v, (↑u⁻¹ : E →L[ℂ] E) ((u : E →L[ℂ] E) v) = v := fun v => congrArg (fun T : E →L[ℂ] E => T v) u.inv_mul
  have h4 : Q s ((↑u⁻¹ : E →L[ℂ] E) e) = 0 := by
    have h5 := congrArg (fun T : E →L[ℂ] E => T ((↑u⁻¹ : E →L[ℂ] E) e)) h1
    change (u : E →L[ℂ] E) (Q s ((↑u⁻¹ : E →L[ℂ] E) e)) = Q t ((u : E →L[ℂ] E) ((↑u⁻¹ : E →L[ℂ] E) e)) at h5
    rw [h2, he] at h5
    rw [← h3 (Q s _), h5, map_zero]
  refine ⟨(↑u⁻¹ : E →L[ℂ] E) e, h4, ?_⟩
  have h6 := h2 e
  rw [hu] at h6
  change Q t (Q s ((↑u⁻¹ : E →L[ℂ] E) e)) + (1 - Q t) ((1 - Q s) ((↑u⁻¹ : E →L[ℂ] E) e)) = e at h6
  have h7 : (1 - Q s) ((↑u⁻¹ : E →L[ℂ] E) e) = (↑u⁻¹ : E →L[ℂ] E) e := by
    change (↑u⁻¹ : E →L[ℂ] E) e - Q s ((↑u⁻¹ : E →L[ℂ] E) e) = _
    rw [h4, sub_zero]
  rwa [h4, map_zero, zero_add, h7] at h6

/-- **For an analytic family of nonzero idempotents Q(t) on an open set S ⊂ ℝ** there is a constant vector e with Q(t)e ≠ 0 for
all t ∈ S. -/
theorem avoid [FiniteDimensional ℂ E] {S : Set ℝ} (ho : IsOpen S) {Q : ℝ → E →L[ℂ] E} (hQ : AnalyticOnNhd ℝ Q S)
    (hq : ∀ t ∈ S, IsIdempotentElem (Q t)) (h0 : ∀ t ∈ S, Q t ≠ 0) : ∃ e : E, ∀ t ∈ S, Q t e ≠ 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨0, fun t ht => absurd ht (notMem_empty t)⟩
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let M : Set (ℝ × E) := {p | p.1 ∈ S ∧ Q p.1 p.2 = 0}
  have hdim : ∀ s ∈ S, 1 + finrank ℝ (Q s).ker < finrank ℝ E := by
    intro s hs
    have h1 : finrank ℂ (Q s).ker < finrank ℂ E := by
      refine Submodule.finrank_lt fun h => h0 s hs ?_
      ext v
      have : v ∈ (Q s).ker := h ▸ Submodule.mem_top
      exact this
    have h2 := finrank_real_of_complex (Q s).ker
    have h3 := finrank_real_of_complex E
    omega
  have hM : dimH M ≤ ((finrank ℝ E - 1 : ℕ) : ENNReal) := by
    by_contra! h
    obtain ⟨⟨s, e⟩, ⟨hs, -⟩, hV⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
    have hk : ∀ᶠ t in 𝓝 s, (∀ e, Q t e = 0 → ∃ w, Q s w = 0 ∧ (1 - Q t) w = e) ∧ t ∈ S :=
      (kernel_near (hQ s hs).continuousAt (mem_of_superset (ho.mem_nhds hs) hq)).and (ho.mem_nhds hs)
    let K := (Q s).ker
    let f : ℝ × K → ℝ × E := fun p => (p.1, (1 - Q p.1) (p.2 : E))
    have hf : DifferentiableOn ℝ f (S ×ˢ univ) := by
      rintro ⟨t, w⟩ ⟨ht, -⟩
      have h1 : AnalyticAt ℝ (fun p : ℝ × K => (1 - Q p.1)) (t, w) :=
        analyticAt_const.sub (AnalyticAt.comp (g := Q) (f := Prod.fst) (hQ t ht) analyticAt_fst)
      have h2 : AnalyticAt ℝ (fun p : ℝ × K => (p.2 : E)) (t, w) :=
        ((K.subtypeL.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ ℝ K)).analyticAt _
      exact (analyticAt_fst.prod (analytic_apply h1 h2)).differentiableAt.differentiableWithinAt
    have h1 : f '' (S ×ˢ univ) ∈ 𝓝[M] (s, e) := by
      have h2 : {p : ℝ × E | (∀ e, Q p.1 e = 0 → ∃ w, Q s w = 0 ∧ (1 - Q p.1) w = e) ∧ p.1 ∈ S} ∈ 𝓝 (s, e) :=
        (continuousAt_fst (p := (s, e))).eventually hk
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with p h3 h4
      obtain ⟨w, h5, h6⟩ := h3.1 p.2 h4.2
      exact ⟨(p.1, ⟨w, h5⟩), ⟨h3.2, trivial⟩, Prod.ext rfl h6⟩
    have h2 := (hV _ h1).trans_le (hf.dimH_image_le.trans (dimH_mono (subset_univ _)))
    rw [Real.dimH_univ_eq_finrank, finrank_prod, finrank_self, Nat.cast_lt] at h2
    have h3 : 1 + finrank ℝ K < finrank ℝ E := hdim s hs
    omega
  have hb : dimH (Prod.snd '' M) < finrank ℝ E := by
    refine ((LipschitzWith.prod_snd.dimH_image_le M).trans hM).trans_lt ?_
    rw [Nat.cast_lt]
    have := hdim s₀ hs₀
    omega
  obtain ⟨e, he⟩ := (dense_compl_of_dimH_lt_finrank hb).nonempty
  exact ⟨e, fun t ht h => he ⟨(t, e), ⟨ht, h⟩, rfl⟩⟩

#print axioms avoid
end XXZ.AnnalsGibbs.TBA.Bridge.Rel
end
