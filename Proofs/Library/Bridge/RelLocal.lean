import Bridge.RelSplit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
The local step in the proof of Rellich's theorem for an analytic family of normal operators A(t) on a finite-dimensional complex
Hilbert space E, t real.  All statements are about a neighbourhood of one point x.

* `cut`: let Q be an analytic family of projections that commutes with A, and w an analytic unit section of Q with ⟪w, Aw⟫ = a.
  Then either AQ = aQ near x, or there is an analytic family of nonzero projections below Q that commutes with A and does not
  contain w(x).  In the second case (A - a)Q = (t-x)^n B(t) with B(x) ≠ 0; B is normal and ⟪w, Bw⟫ = 0, also at t = x.  A normal
  operator B(x) ≠ 0 has an eigenvalue β ≠ 0, w(x) is not an eigenvector for β, and the new family is the one of `projection` for
  p(B(t)), where p(B(x)) is the projection on the eigenspace of β.
* `local_step`: every analytic family of nonzero projections that commutes with A contains an analytic unit eigenvector of A.  A
  family with minimal range at x is in the first case of `cut`.
* `commute_rankOne`: a normal operator commutes with the projection on an eigenvector.
-/

noncomputable section
open Filter Topology
open InnerProductSpace (rankOne)
open scoped InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rel

/-- Two functions that are continuous at x and agree near x, except possibly at x, agree near x. -/
theorem fill {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℝ → X} {x : ℝ} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) (h : ∀ᶠ t in 𝓝[≠] x, f t = g t) : ∀ᶠ t in 𝓝 x, f t = g t :=
  (hf.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg).1 h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {u v : ℝ → E} {x : ℝ}
  {A P Q : ℝ → E →L[ℂ] E}

/-- The inner product of two analytic functions is analytic. -/
theorem analytic_inner (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) : AnalyticAt ℝ (fun t => ⟪u t, v t⟫_ℂ) x :=
  (hu.contDiffAt.inner ℂ hv.contDiffAt).analyticAt

/-- An analytic family of operators maps analytic functions to analytic functions. -/
theorem analytic_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → E →L[ℂ] E} {v : X → E} {x : X}
    (hA : AnalyticAt ℝ A x) (hv : AnalyticAt ℝ v x) : AnalyticAt ℝ (fun t => A t (v t)) x :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).contDiff.restrict_scalars ℝ
    |>.comp₂_contDiffAt hA.contDiffAt hv.contDiffAt).analyticAt

/-- The operators |u⟩⟨v| are analytic in t if u and v are. -/
theorem analytic_rankOne (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun t => rankOne ℂ (u t) (v t)) x := by
  have hb : IsBoundedBilinearMap ℝ (fun p : E × E => rankOne ℂ p.1 p.2) :=
    { add_left := fun a b c => by simp
      smul_left := fun c a b => by
        ext z
        exact smul_comm _ _ _
      add_right := fun a b c => by simp
      smul_right := fun c a b => by
        ext z
        change ⟪c • b, z⟫_ℂ • a = c • ⟪b, z⟫_ℂ • a
        rw [← Complex.coe_smul c b, inner_smul_left, Complex.conj_ofReal, mul_smul, Complex.coe_smul]
      bound := ⟨1, one_pos, fun a b => by simp⟩ }
  exact (hb.contDiff.comp₂_contDiffAt hu.contDiffAt hv.contDiffAt).analyticAt

/-- The normalized section v/‖v‖ is analytic where v does not vanish. -/
theorem analytic_normalize (hv : AnalyticAt ℝ v x) (h : v x ≠ 0) : AnalyticAt ℝ (fun t => (‖v t‖⁻¹:ℝ) • v t) x :=
  ((hv.contDiffAt.norm ℂ h).analyticAt.inv (norm_ne_zero_iff.2 h)).smul hv

omit [CompleteSpace E] in
/-- v/‖v‖ is a unit vector. -/
theorem normalize_norm {a : E} (h : a ≠ 0) : ‖(‖a‖⁻¹:ℝ) • a‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

omit [CompleteSpace E] in
/-- An operator on a finite-dimensional space has a finite spectrum. -/
theorem finite_spectrum [FiniteDimensional ℂ E] (b : E →L[ℂ] E) : (spectrum ℂ b).Finite := by
  have h := AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap (𝕜 := ℂ) E) (b : E →ₗ[ℂ] E)
  have e : Module.End.toContinuousLinearMap (𝕜 := ℂ) E (b : E →ₗ[ℂ] E) = b := by ext; rfl
  rw [e] at h
  rw [h]
  exact Module.End.finite_spectrum _

/-- An element that commutes with b commutes with p(b) for every polynomial p. -/
theorem commute_aeval {R : Type*} [Ring R] [Algebra ℂ R] {b Z : R} (h : Commute Z b) (p : Polynomial ℂ) :
    Commute Z (Polynomial.aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact (show Commute Z (algebraMap ℂ R c) from (Algebra.commutes c Z).symm).mul_right (h.pow_right n)

/-- If M is normal and commutes with the projection Q, then (M - a)Q is normal. -/
theorem normal_mul {R : Type*} [CStarAlgebra R] {M Q : R} (hM : IsStarNormal M) (hQ : IsStarProjection Q)
    (h : Commute M Q) (a : ℂ) : IsStarNormal ((M - a • 1) * Q) := by
  have h1 : Commute (star M) Q := by simpa [hQ.isSelfAdjoint.star_eq] using h.star_star
  have h2 : Commute (M - a • 1) Q := h.sub_left ((Commute.one_left _).smul_left _)
  have h3 : Commute (star (M - a • 1)) Q := by simpa [hQ.isSelfAdjoint.star_eq] using h2.star_star
  have h4 : Commute (star (M - a • 1)) (M - a • 1) := by
    rw [star_sub, star_smul, star_one]
    exact (hM.star_comm_self.sub_right ((Commute.one_right _).smul_right _)).sub_left ((Commute.one_left _).smul_left _)
  refine ⟨?_⟩
  rw [star_mul, hQ.isSelfAdjoint.star_eq]
  exact (h2.symm.mul_right (Commute.refl Q)).mul_left (h4.mul_right h3)

/-- **One splitting step.**  Q is an analytic family of projections commuting with the normal family A, and w an analytic unit
section of it with ⟪w, A w⟫ = a.  Either A = a on the range of Q near x, or there is an analytic family Q' of nonzero projections
below Q that commutes with A and does not contain w(x). -/
theorem cut [FiniteDimensional ℂ E] {w : ℝ → E} {a : ℝ → ℂ} (hA : AnalyticAt ℝ A x) (hn : ∀ᶠ t in 𝓝 x, IsStarNormal (A t))
    (hQ : AnalyticAt ℝ Q x) (hq : ∀ᶠ t in 𝓝 x, IsStarProjection (Q t) ∧ Commute (A t) (Q t))
    (hw : AnalyticAt ℝ w x) (ha : AnalyticAt ℝ a x)
    (hwq : ∀ᶠ t in 𝓝 x, ‖w t‖ = 1 ∧ Q t (w t) = w t ∧ ⟪w t, A t (w t)⟫_ℂ = a t) :
    (∀ᶠ t in 𝓝 x, A t * Q t = a t • Q t) ∨ ∃ Q' : ℝ → E →L[ℂ] E, AnalyticAt ℝ Q' x ∧
      (∀ᶠ t in 𝓝 x, IsStarProjection (Q' t) ∧ Commute (A t) (Q' t) ∧ Q t * Q' t = Q' t) ∧ Q' x ≠ 0 ∧ Q' x (w x) ≠ w x := by
  have hD : AnalyticAt ℝ (fun t => A t * Q t - a t • Q t) x := (hA.mul hQ).sub (ha.smul hQ)
  by_cases hz : ∀ᶠ t in 𝓝 x, A t * Q t - a t • Q t = 0
  · exact Or.inl (hz.mono fun t ht => sub_eq_zero.1 ht)
  right
  obtain ⟨n, B, hB, hB0, he⟩ := hD.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hz
  -- the properties of B for t ≠ x, and at x by continuity
  have hne : ∀ᶠ t in 𝓝[≠] x, (t - x) ^ n ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht using pow_ne_zero _ (sub_ne_zero.2 ht)
  have hall := (hne.and (((he.and hn).and (hq.and hwq)).filter_mono nhdsWithin_le_nhds))
  have hBe : ∀ᶠ t in 𝓝[≠] x, B t = ((t - x) ^ n)⁻¹ • ((A t - a t • 1) * Q t) := by
    filter_upwards [hall] with t ⟨h1, ⟨h2, _⟩, _⟩
    rw [sub_mul, smul_mul_assoc, one_mul, h2, smul_smul, inv_mul_cancel₀ h1, one_smul]
  have b1 : ∀ᶠ t in 𝓝 x, star (B t) * B t = B t * star (B t) := by
    refine fill (hB.continuousAt.star.mul hB.continuousAt) (hB.continuousAt.mul hB.continuousAt.star) ?_
    filter_upwards [hall, hBe] with t ⟨_, ⟨_, h3⟩, ⟨h4, h5⟩, _⟩ h6
    have := normal_mul h3 h4 h5 (a t)
    rw [h6]
    exact star_comm_self' _
  have b2 : ∀ᶠ t in 𝓝 x, Q t * B t = B t := by
    refine fill (hQ.continuousAt.mul hB.continuousAt) hB.continuousAt ?_
    filter_upwards [hall, hBe] with t ⟨_, _, ⟨h4, h5⟩, _⟩ h6
    have h2 : Commute (A t - a t • 1) (Q t) := h5.sub_left ((Commute.one_left _).smul_left _)
    rw [h6, mul_smul_comm, ← mul_assoc, ← h2.eq, mul_assoc, h4.isIdempotentElem.eq]
  have b3 : ∀ᶠ t in 𝓝 x, B t * Q t = B t := by
    refine fill (hB.continuousAt.mul hQ.continuousAt) hB.continuousAt ?_
    filter_upwards [hall, hBe] with t ⟨_, _, ⟨h4, _⟩, _⟩ h6
    rw [h6, smul_mul_assoc, mul_assoc, h4.isIdempotentElem.eq]
  have b4 : ∀ᶠ t in 𝓝 x, A t * B t = B t * A t := by
    refine fill (hA.continuousAt.mul hB.continuousAt) (hB.continuousAt.mul hA.continuousAt) ?_
    filter_upwards [hall, hBe] with t ⟨_, _, ⟨_, h5⟩, _⟩ h6
    rw [h6]
    exact (((Commute.refl _).sub_right ((Commute.one_right _).smul_right _)).mul_right h5).smul_right _
  have b5 : ∀ᶠ t in 𝓝 x, ⟪w t, B t (w t)⟫_ℂ = 0 := by
    refine fill (analytic_inner hw (analytic_apply hB hw)).continuousAt continuousAt_const ?_
    filter_upwards [hall, hBe] with t ⟨_, _, _, h7, h8, h9⟩ h6
    have h : ((A t - a t • 1) * Q t) (w t) = A t (w t) - a t • w t := by
      change (A t - a t • 1) (Q t (w t)) = _
      rw [h8]
      rfl
    rw [h6]
    change ⟪w t, ((t - x) ^ n)⁻¹ • ((A t - a t • 1) * Q t) (w t)⟫_ℂ = 0
    rw [h, ← Complex.coe_smul, inner_smul_right, inner_sub_right, inner_smul_right, h9, inner_self_eq_norm_sq_to_K, h7]
    simp
  -- the spectral projection of B(x) for an eigenvalue β ≠ 0
  obtain ⟨β, p, hβ, hp0, hp1, hp2⟩ := eigenpolynomial ⟨b1.self_of_nhds⟩ hB0 (finite_spectrum _)
  obtain ⟨R, hR, hRx, hr⟩ := projection (hB.aeval_polynomial p) hp1 (by
    filter_upwards [b1] with t ht
    have : IsStarNormal (B t) := ⟨ht⟩
    rw [← cfc_polynomial p (B t)]
    infer_instance)
  have hx : Polynomial.aeval (B x) p * Q x = Polynomial.aeval (B x) p := by
    have h1 := (commute_aeval (Commute.refl (B x)) p).eq
    calc _ = β⁻¹ • (B x * Polynomial.aeval (B x) p) * Q x := by rw [hp2, smul_smul, inv_mul_cancel₀ hβ, one_smul]
      _ = β⁻¹ • (B x * Polynomial.aeval (B x) p) := by rw [h1, smul_mul_assoc, mul_assoc, b3.self_of_nhds]
      _ = _ := by rw [hp2, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  refine ⟨fun t => R t * Q t, hR.mul hQ, ?_, ?_, ?_⟩
  · filter_upwards [hr, hq, b2, b3, b4] with t ⟨h1, h2⟩ ⟨h3, h4⟩ h5 h6 h7
    have h8 : Commute (Q t) (R t) := h2 _ (commute_aeval (h5.trans h6.symm) p)
    refine ⟨h1.mul h3 h8.symm, (h2 _ (commute_aeval h7 p)).mul_right h4, ?_⟩
    rw [← mul_assoc, h8.eq, mul_assoc, h3.isIdempotentElem.eq]
  · simp only [hRx, hx]
    exact hp0
  · simp only [hRx, hx]
    intro h
    have h1 : B x (w x) = β • w x := by
      have h2 := congrArg (fun T : E →L[ℂ] E => T (w x)) hp2
      change B x (Polynomial.aeval (B x) p (w x)) = β • (Polynomial.aeval (B x) p (w x)) at h2
      rwa [h] at h2
    have h2 := b5.self_of_nhds
    rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, hwq.self_of_nhds.1] at h2
    exact hβ (by simpa using h2)

/-- **The local step**: a nonzero analytic family of projections commuting with A contains an analytic unit eigenvector of A. -/
theorem local_step [FiniteDimensional ℂ E] (hA : AnalyticAt ℝ A x) (hn : ∀ᶠ t in 𝓝 x, IsStarNormal (A t))
    (hP : AnalyticAt ℝ P x) (hp : ∀ᶠ t in 𝓝 x, IsStarProjection (P t) ∧ Commute (A t) (P t)) (h0 : P x ≠ 0) :
    ∃ (w : ℝ → E) (a : ℝ → ℂ), AnalyticAt ℝ w x ∧ AnalyticAt ℝ a x ∧
      ∀ᶠ t in 𝓝 x, ‖w t‖ = 1 ∧ P t (w t) = w t ∧ A t (w t) = a t • w t := by
  let S : Set (Submodule ℂ E) := {K | ∃ Q : ℝ → E →L[ℂ] E, AnalyticAt ℝ Q x ∧
    (∀ᶠ t in 𝓝 x, IsStarProjection (Q t) ∧ Commute (A t) (Q t) ∧ P t * Q t = Q t) ∧ Q x ≠ 0 ∧ K = (Q x).range}
  obtain ⟨K, ⟨Q, hQ, hq, hQ0, rfl⟩, hmin⟩ := wellFounded_lt.has_min S
    ⟨_, P, hP, hp.mono fun t ht => ⟨ht.1, ht.2, ht.1.isIdempotentElem⟩, h0, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, Q x e ≠ 0 := by
    by_contra! h
    exact hQ0 (ContinuousLinearMap.ext h)
  have hv : AnalyticAt ℝ (fun t => Q t e) x := analytic_apply hQ analyticAt_const
  have hw := analytic_normalize hv he
  set w : ℝ → E := fun t => (‖Q t e‖⁻¹:ℝ) • Q t e with hwd
  have ha := analytic_inner hw (analytic_apply hA hw)
  have hw1 : ∀ᶠ t in 𝓝 x, ‖w t‖ = 1 ∧ Q t (w t) = w t := by
    filter_upwards [hv.continuousAt.eventually_ne he, hq] with t h1 h2
    refine ⟨normalize_norm h1, ?_⟩
    have h : Q t (Q t e) = Q t e := congrArg (fun T : E →L[ℂ] E => T e) h2.1.isIdempotentElem
    simp only [hwd]
    rw [← Complex.coe_smul, map_smul, h]
  rcases cut hA hn hQ (hq.mono fun t ht => ⟨ht.1, ht.2.1⟩) hw ha (hw1.mono fun t ht => ⟨ht.1, ht.2, rfl⟩) with h | h
  · refine ⟨w, _, hw, ha, ?_⟩
    filter_upwards [h, hw1, hq] with t h1 h2 h3
    have e1 := congrArg (fun T : E →L[ℂ] E => T (w t)) h1
    have e2 := congrArg (fun T : E →L[ℂ] E => T (w t)) h3.2.2
    change A t (Q t (w t)) = ⟪w t, A t (w t)⟫_ℂ • Q t (w t) at e1
    change P t (Q t (w t)) = Q t (w t) at e2
    rw [h2.2] at e1 e2
    exact ⟨h2.1, e2, e1⟩
  · obtain ⟨Q', hQ', hq', h0', hne⟩ := h
    refine absurd ?_ (hmin (Q' x).range ⟨Q', hQ', ?_, h0', rfl⟩)
    · have h1 := hq'.self_of_nhds
      refine lt_of_le_of_ne ?_ fun h => hne ?_
      · rintro _ ⟨y, rfl⟩
        exact ⟨Q' x y, congrArg (fun T : E →L[ℂ] E => T y) h1.2.2⟩
      · have h2 : w x ∈ (Q' x).range := by
          rw [h]
          exact ⟨w x, hw1.self_of_nhds.2⟩
        obtain ⟨y, hy⟩ := h2
        change Q' x y = w x at hy
        rw [← hy]
        exact congrArg (fun T : E →L[ℂ] E => T y) h1.1.isIdempotentElem
    · filter_upwards [hq, hq'] with t h1 h2
      refine ⟨h2.1, h2.2.1, ?_⟩
      rw [← h2.2.2, ← mul_assoc, h1.2.2]

/-- If w is an eigenvector of a normal operator, then it is one of the adjoint, with the conjugate eigenvalue. -/
theorem adjoint_eigen {T : E →L[ℂ] E} (hT : IsStarNormal T) {w : E} {a : ℂ} (h : T w = a • w) :
    ContinuousLinearMap.adjoint T w = (starRingEnd ℂ a) • w := by
  have h1 : IsStarNormal (T - a • 1) := by simpa using normal_mul hT (IsStarProjection.one _) (Commute.one_right T) a
  have h2 : (T - a • 1) w = 0 := by
    change T w - a • w = 0
    rw [h, sub_self]
  have h3 := (ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff h1 w).2 h2
  rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_smul, star_one] at h3
  exact sub_eq_zero.1 h3

/-- The projection on an eigenvector of a normal operator commutes with it. -/
theorem commute_rankOne {T : E →L[ℂ] E} (hT : IsStarNormal T) {w : E} {a : ℂ} (h : T w = a • w) :
    Commute T (rankOne ℂ w w) := by
  change T ∘L rankOne ℂ w w = rankOne ℂ w w ∘L T
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp, h, adjoint_eigen hT h]
  simp

#print axioms cut
#print axioms local_step
#print axioms commute_rankOne
end XXZ.AnnalsGibbs.TBA.Bridge.Rel
end
