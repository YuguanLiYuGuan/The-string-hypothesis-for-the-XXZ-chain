import XXZ.FcGeneric
import XXZ.FcBoxEmbed

/-! Upper bound on the number of distinct points in a generic fibre.
Use the finite generating family of the coordinate ring. Mathlib's
`exists_linearIndepOn_smul_mem_span` gives an independent subfamily
whose span contains a fixed nonzero multiple of the entire ring.
Off the zero set of that multiplier, linear independence of the
evaluation maps is preserved on restriction to this family. -/

noncomputable section
open MvPolynomial
namespace XXZ.Step37.WeightedMap

section

variable {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
  [Algebra ℂ S] [Algebra ℂ A] {ι : Type} {m : ℕ}

/-- Distinct algebra homomorphisms extending a fixed character remain
independent on a family that spans after multiplication by b, provided
the character does not kill b. -/
private theorem independent_restriction (v : ι → A) (b : S)
    (hspan : ∀ p : A, b • p ∈ Submodule.span S (Set.range v))
    (ψ : S →ₐ[ℂ] ℂ) (hb : ψ b ≠ 0)
    (φ : Fin m → A →ₐ[ℂ] ℂ) (hφ : Function.Injective φ)
    (he : ∀ a s, φ a (algebraMap S A s) = ψ s) :
    LinearIndependent ℂ (fun a i => φ a (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let L := ∑ a, c a • (φ a).toLinearMap
  have hL (p : A) : L p = ∑ a, c a * φ a p := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul]
  have hmul (s : S) (p : A) : L (s • p) = ψ s * L p := by
    rw [hL, hL, Algebra.smul_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, he, mul_left_comm]
  have hzero (p : A) (hp : p ∈ Submodule.span S (Set.range v)) : L p = 0 := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨i,rfl⟩ := hp
      rw [hL]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc i
    | zero => exact map_zero L
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul s p _ hp => rw [hmul, hp, mul_zero]
  have h : L = 0 := by
    apply LinearMap.ext
    intro p
    have hbp := hzero _ (hspan p)
    rw [hmul] at hbp
    exact (mul_eq_zero.mp hbp).resolve_left hb
  exact Fintype.linearIndependent_iff.mp
    ((linearIndependent_algHom_toLinearMap ℂ A ℂ).comp φ hφ) c h

end

variable {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℂ)
local notation "A" => MvPolynomial σ ℂ

omit [Fintype σ] in
private theorem eval_over (hi : AlgebraicIndependent ℂ f) {x y : σ → ℂ}
    (h : ∀ i, eval x (f i) = y i) (s : ring f) :
    aeval x (algebraMap (ring f) (A) s) = value f hi y s := by
  have he : (aeval (R := ℂ) x).comp (aeval f) = aeval y := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, aeval_eq_eval, h]
  change _ = aeval y (hi.aevalEquiv.symm s)
  rw [← he, AlgHom.comp_apply, ← hi.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]

attribute [local instance] FractionRing.liftAlgebra

/-- One nonzero polynomial excludes all fibres with more distinct points
than the generic rank. Only finite lists of distinct points are needed. -/
theorem generic_upper [Module.Finite (ring f) (A)] :
    ∃ b : A, b ≠ 0 ∧ ∀ y : σ → ℂ, eval y b ≠ 0 →
      ∀ (m : ℕ) (x : Fin m → σ → ℂ), Function.Injective x →
        (∀ a i, eval (x a) (f i) = y i) → m ≤ genericRank (ring f) (A) := by
  classical
  obtain ⟨k,v,hv⟩ := Module.Finite.exists_fin (R := ring f) (M := A)
  obtain ⟨I,hI,b,hb,hspan⟩ := exists_linearIndepOn_smul_mem_span hv
  let u : I → A := v ∘ Subtype.val
  have hI' : LinearIndependent (ring f) u := hI
  have hu (p : A) : b • p ∈ Submodule.span (ring f) (Set.range u) := by
    rw [show Set.range u = v '' I from (Set.image_eq_range v I).symm]
    exact hspan p
  have hi := independent f
  refine ⟨hi.aevalEquiv.symm b, (map_ne_zero_iff _ hi.aevalEquiv.symm.injective).mpr hb, ?_⟩
  intro y hy m x hx he
  have hφ : Function.Injective (fun a => aeval (R := ℂ) (x a)) := by
    intro a a' h
    apply hx
    funext i
    simpa only [aeval_X] using DFunLike.congr_fun h (X i)
  have hb' : value f hi y b ≠ 0 := by
    change aeval y (hi.aevalEquiv.symm b) ≠ 0
    rwa [aeval_eq_eval]
  have hli := independent_restriction u b hu (value f hi y) hb' _ hφ
    (fun a s => eval_over f hi (he a) s)
  have hle : m ≤ Fintype.card I := by
    simpa only [Fintype.card_fin, Module.finrank_pi] using hli.fintype_card_le_finrank
  rw [genericRank, IsFractionRing.finrank_eq (ring f) (FractionRing (ring f)) (A) (FractionRing (A))]
  exact hle.trans hI'.fintype_card_le_finrank

end XXZ.Step37.WeightedMap
