import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.LinearAlgebra.Lagrange

/-!
Analytic families of projections in a Banach algebra, first part of the proof of Rellich's theorem.

* `root`: near 1 there is an analytic square root g, and g(y) commutes with every element that commutes with y.  It is the local
  inverse of x ↦ x²; the commutation follows from the uniqueness of the root near 1, applied to (1+eZ) g(y) (1+eZ)⁻¹ for small e.
* `involution`: if T is analytic at x and T(x)² = 1, then F = T (T²)^(-1/2) is analytic at x, F(x) = T(x), F² = 1 near x.
* `projection`: in a C*-algebra an analytic family of normal elements that is idempotent at x can be replaced by a family
  of projections Q, analytic at x, with the same value at x; Q(t) commutes with all that commutes with the given family at t.
* `eigenpolynomial`: for a normal b ≠ 0 with finite spectrum there are an eigenvalue β ≠ 0 and a polynomial p such that p(b) is a
  nonzero idempotent and b p(b) = β p(b).
-/

noncomputable section
open Filter Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rel

section Root
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- **An analytic square root near 1**; it commutes with everything its argument commutes with. -/
theorem root : ∃ g : R → R, AnalyticAt ℝ g 1 ∧ g 1 = 1 ∧
    ∀ᶠ y in 𝓝 (1 : R), g y * g y = y ∧ ∀ Z, Commute Z y → Commute Z (g y) := by
  let f : R → R := fun x => x * x
  have ha : AnalyticAt ℝ f 1 := analyticAt_id.mul analyticAt_id
  let i : R ≃L[ℝ] R := ContinuousLinearEquiv.smulLeft (Units.mk0 (2:ℝ) two_ne_zero)
  have hd : HasStrictFDerivAt f (i : R →L[ℝ] R) 1 := by
    have h := (hasStrictFDerivAt_id (𝕜 := ℝ) (1:R)).mul' (hasStrictFDerivAt_id (1:R))
    convert! h using 1
    ext x
    simp [i, two_smul]
  let T := hd.toOpenPartialHomeomorph f
  have h1 : (1:R) ∈ T.source := hd.mem_toOpenPartialHomeomorph_source
  have hT : ⇑T = f := hd.toOpenPartialHomeomorph_coe
  have hf : f 1 = 1 := one_mul 1
  have h2 : T.symm 1 = 1 := by simpa [hT, hf] using T.left_inv h1
  have h3 : (1:R) ∈ T.target := by simpa [hT, hf] using T.map_source h1
  refine ⟨T.symm, ?_, h2, ?_⟩
  · have h := T.analyticAt_symm' (i := i) h1 (by rwa [hT]) (by rw [hT]; exact hd.hasFDerivAt.fderiv)
    simpa [hT, hf] using h
  filter_upwards [T.open_target.mem_nhds h3] with y hy
  have h4 : T.symm y * T.symm y = y := by simpa [hT, f] using T.right_inv hy
  refine ⟨h4, fun Z hZ => ?_⟩
  have hv : ContinuousAt (fun e : ℝ => 1 + e • Z) 0 := by fun_prop
  have hc : ContinuousAt (fun e : ℝ => (1 + e • Z) * T.symm y * Ring.inverse (1 + e • Z)) 0 := by
    refine (hv.mul continuousAt_const).mul (ContinuousAt.comp (g := Ring.inverse) ?_ hv)
    simpa using NormedRing.inverse_continuousAt (1 : Rˣ)
  have hs : ∀ᶠ e : ℝ in 𝓝 0, (1 + e • Z) * T.symm y * Ring.inverse (1 + e • Z) ∈ T.source := by
    refine hc.eventually_mem (T.open_source.mem_nhds ?_)
    simpa using T.map_target hy
  have hu : ∀ᶠ e : ℝ in 𝓝 0, IsUnit (1 + e • Z) := hv.eventually_mem (Units.isOpen.mem_nhds (by simp))
  obtain ⟨e, ⟨h5, u, h6⟩, h7⟩ := (((hs.and hu).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0:ℝ))).exists
  rw [← h6, Ring.inverse_unit] at h5
  have h8 : Commute (u:R) y := by
    rw [h6]
    exact (Commute.one_left _).add_left (hZ.smul_left e)
  have h9 : (u:R) * T.symm y * ↑u⁻¹ = T.symm y := by
    refine T.injOn h5 (T.map_target hy) ?_
    rw [T.right_inv hy, hT]
    change (u:R) * T.symm y * ↑u⁻¹ * ((u:R) * T.symm y * ↑u⁻¹) = y
    calc _ = (u:R) * (T.symm y * T.symm y) * ↑u⁻¹ := by simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = y := by rw [h4, h8.eq, mul_assoc, Units.mul_inv, mul_one]
  have ha : Commute (u:R) (T.symm y) := by
    have h := congrArg (· * (u:R)) h9
    exact (by simpa [mul_assoc] using h : (u:R) * T.symm y = T.symm y * u)
  rw [h6] at ha
  have hb : Commute (e • Z) (T.symm y) := by simpa using ha.sub_left (Commute.one_left _)
  simpa [smul_smul, inv_mul_cancel₀ (show e ≠ 0 from h7)] using hb.smul_left e⁻¹

/-- **An analytic family with T(x)² = 1 can be replaced by an analytic family of involutions** with the same value at x. -/
theorem involution {T : ℝ → R} {x : ℝ} (hT : AnalyticAt ℝ T x) (h : T x * T x = 1) :
    ∃ F : ℝ → R, AnalyticAt ℝ F x ∧ F x = T x ∧
      ∀ᶠ t in 𝓝 x, F t * F t = 1 ∧ ∀ Z, Commute Z (T t) → Commute Z (F t) := by
  obtain ⟨g, hg, h1, hy⟩ := root (R := R)
  have hs : AnalyticAt ℝ (fun t => T t * T t) x := hT.mul hT
  have hi : AnalyticAt ℝ (fun t => Ring.inverse (T t * T t)) x := by
    refine AnalyticAt.comp (g := Ring.inverse) ?_ hs
    rw [h]
    exact analyticAt_inverse (1 : Rˣ)
  have hx : Ring.inverse (T x * T x) = 1 := by rw [h, Ring.inverse_one]
  refine ⟨fun t => T t * g (Ring.inverse (T t * T t)), hT.mul (AnalyticAt.comp (g := g) (by rwa [hx]) hi), ?_, ?_⟩
  · simp only [hx, h1, mul_one]
  have hu : ∀ᶠ t in 𝓝 x, IsUnit (T t * T t) := hs.continuousAt.eventually_mem (Units.isOpen.mem_nhds (by simp [h]))
  have hn : ∀ᶠ t in 𝓝 x, g (Ring.inverse (T t * T t)) * g (Ring.inverse (T t * T t)) = Ring.inverse (T t * T t) ∧
      ∀ Z, Commute Z (Ring.inverse (T t * T t)) → Commute Z (g (Ring.inverse (T t * T t))) := by
    have h : Tendsto (fun t => Ring.inverse (T t * T t)) (𝓝 x) (𝓝 1) := by simpa only [hx] using hi.continuousAt.tendsto
    exact h.eventually hy
  filter_upwards [hu, hn] with t ⟨u, hu⟩ ⟨hr, hc⟩
  have hz : ∀ Z, Commute Z (T t) → Commute Z (g (Ring.inverse (T t * T t))) := by
    intro Z hZ
    refine hc Z ?_
    rw [← hu, Ring.inverse_unit]
    refine Commute.units_inv_right ?_
    rw [hu]
    exact hZ.mul_right hZ
  refine ⟨?_, fun Z hZ => hZ.mul_right (hz Z hZ)⟩
  calc _ = (T t * T t) * (g (Ring.inverse (T t * T t)) * g (Ring.inverse (T t * T t))) := by
        rw [mul_assoc, ← mul_assoc _ (T t), ← (hz _ (Commute.refl _)).eq]
        simp only [mul_assoc]
    _ = 1 := by rw [hr, ← hu, Ring.inverse_unit, Units.mul_inv]

end Root

section Star
variable {R : Type*} [CStarAlgebra R]

/-- **An analytic family of normal elements that is idempotent at x can be replaced by an analytic family of projections** with
the same value at x. -/
theorem projection {T : ℝ → R} {x : ℝ} (hT : AnalyticAt ℝ T x) (h : T x * T x = T x)
    (hn : ∀ᶠ t in 𝓝 x, IsStarNormal (T t)) :
    ∃ Q : ℝ → R, AnalyticAt ℝ Q x ∧ Q x = T x ∧
      ∀ᶠ t in 𝓝 x, IsStarProjection (Q t) ∧ ∀ Z, Commute Z (T t) → Commute Z (Q t) := by
  have ha : AnalyticAt ℝ (fun t => (2:ℝ) • T t - 1) x := (hT.const_smul (c := (2:ℝ))).sub analyticAt_const
  obtain ⟨F, hF, h1, h2⟩ := involution ha (by
    simp only [sub_mul, mul_sub, smul_mul_smul_comm, h, mul_one, one_mul]
    module)
  refine ⟨fun t => (2⁻¹:ℝ) • (F t + 1), (hF.add analyticAt_const).const_smul, ?_, ?_⟩
  · simp only [h1]
    module
  filter_upwards [h2, hn] with t ⟨h3, h4⟩ h5
  have h6 : ∀ Z, Commute Z (T t) → Commute Z (F t) := fun Z hZ =>
    h4 Z ((hZ.smul_right (2:ℝ)).sub_right (Commute.one_right _))
  have h7 : Commute (star (F t)) (F t) := by
    refine h6 _ ?_
    have h := (h6 (star (T t)) h5.star_comm_self).star_star
    rw [star_star] at h
    exact h.symm
  refine ⟨isStarProjection_iff_isIdempotentElem_and_isStarNormal.2 ⟨?_, ⟨?_⟩⟩, fun Z hZ =>
    ((h6 Z hZ).add_right (Commute.one_right _)).smul_right (2⁻¹:ℝ)⟩
  · change (2⁻¹:ℝ) • (F t + 1) * (2⁻¹:ℝ) • (F t + 1) = (2⁻¹:ℝ) • (F t + 1)
    simp only [add_mul, mul_add, smul_mul_smul_comm, h3, mul_one, one_mul]
    module
  · simp only [star_smul, star_add, star_one, star_trivial]
    exact (((h7.add_right (Commute.one_right _)).add_left (Commute.one_left _)).smul_left _).smul_right _

/-- **For a normal b ≠ 0 with finite spectrum** there are β ≠ 0 and a polynomial p such that p(b) is a nonzero idempotent and
b p(b) = β p(b). -/
theorem eigenpolynomial {b : R} (hb : IsStarNormal b) (h0 : b ≠ 0) (hs : (spectrum ℂ b).Finite) :
    ∃ (β : ℂ) (p : Polynomial ℂ), β ≠ 0 ∧ Polynomial.aeval b p ≠ 0 ∧
      Polynomial.aeval b p * Polynomial.aeval b p = Polynomial.aeval b p ∧
      b * Polynomial.aeval b p = β • Polynomial.aeval b p := by
  have hc : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ b) := fun f => hs.continuousOn f
  obtain ⟨β, hβ, hn⟩ : ∃ β ∈ spectrum ℂ b, β ≠ 0 := by
    by_contra! h
    refine h0 ?_
    rw [← cfc_id ℂ b, ← cfc_zero ℂ b]
    exact cfc_congr fun z hz => h z hz
  have := hs.to_subtype
  classical
  obtain ⟨p, hp⟩ := (Polynomial.exists_eval_eq_iff (fun z : spectrum ℂ b => (z:ℂ))
    (fun z => if (z:ℂ) = β then (1:ℂ) else 0)).2 fun i j h => by simp only [h]
  have hp' : ∀ z ∈ spectrum ℂ b, p.eval z = if z = β then (1:ℂ) else 0 := fun z hz => hp ⟨z, hz⟩
  refine ⟨β, p, hn, ?_, ?_, ?_⟩
  · rw [← cfc_polynomial p b, ← cfc_zero ℂ b, Ne, cfc_eq_cfc_iff_eqOn (hf := hc _) (hg := hc _)]
    intro h
    have := h hβ
    simp [hp' β hβ] at this
  · rw [← cfc_polynomial p b, ← cfc_mul _ _ _ (hc _) (hc _)]
    refine cfc_congr fun z hz => ?_
    simp only [hp' z hz]
    split_ifs <;> simp
  · rw [← cfc_polynomial p b]
    calc b * cfc p.eval b = cfc (fun z => z) b * cfc p.eval b := by rw [cfc_id' ℂ b]
      _ = cfc (fun z => z * p.eval z) b := (cfc_mul _ _ _ (hc _) (hc _)).symm
      _ = cfc (fun z => β • p.eval z) b := cfc_congr fun z hz => by
          simp only [hp' z hz, smul_eq_mul]
          split_ifs with h <;> simp [h]
      _ = β • cfc p.eval b := cfc_smul _ _ _ (hc _)

end Star

#print axioms root
#print axioms involution
#print axioms projection
#print axioms eigenpolynomial
end XXZ.AnnalsGibbs.TBA.Bridge.Rel
end
