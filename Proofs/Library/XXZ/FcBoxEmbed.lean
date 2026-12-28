import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Dimension.Free

/-! Compare a finite torsion-free algebra with a free module of its
generic rank. Neither embedding requires freeness of the algebra.
Only the map from the algebra into the free module needs a common
denominator for all its coordinate functions. -/

noncomputable section
namespace XXZ.Step37.WeightedMap

private theorem clear_coordinates {S M ι : Type} [CommRing S] [IsDomain S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] [Finite ι]
    (f : M →ₗ[S] (ι → FractionRing S)) (hf : Function.Injective f) :
    ∃ g : M →ₗ[S] (ι → S), Function.Injective g := by
  classical
  obtain ⟨G,hG⟩ := Module.Finite.fg_top (R := S) (M := M)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S)
    (fun p : G × ι => f p.1.val p.2)
  let g := (b : S) • f
  have hg (x : M) (i : ι) : IsLocalization.IsInteger S (g x i) := by
    have hx : x ∈ Submodule.span S (G : Set M) := by rw [hG]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact hb (⟨y,hy⟩, i)
    | zero => rw [map_zero, Pi.zero_apply]; exact IsLocalization.isInteger_zero
    | add u v _ _ hu hv =>
      rw [map_add, Pi.add_apply]
      exact IsLocalization.isInteger_add hu hv
    | smul a y _ hy =>
      rw [map_smul, Pi.smul_apply]
      exact IsLocalization.isInteger_smul hy
  have h (x : M) (i : ι) : ∃ a : S, algebraMap S (FractionRing S) a = g x i := hg x i
  choose u hu using h
  let U : M →ₗ[S] (ι → S) :=
    { toFun := u
      map_add' := by
        intro x y
        funext i
        apply IsFractionRing.injective S (FractionRing S)
        rw [Pi.add_apply, map_add, hu, hu, hu, map_add, Pi.add_apply]
      map_smul' := by
        intro a x
        funext i
        apply IsFractionRing.injective S (FractionRing S)
        change algebraMap S (FractionRing S) (u (a • x) i) =
          algebraMap S (FractionRing S) (a * u x i)
        rw [map_mul, hu, hu, map_smul, Pi.smul_apply, Algebra.smul_def] }
  refine ⟨U, fun x y he => hf ?_⟩
  funext i
  apply smul_right_injective (FractionRing S) (nonZeroDivisors.coe_ne_zero b)
  change g x i = g y i
  rw [← hu, ← hu]
  exact congrArg (algebraMap S (FractionRing S)) (congrFun he i)

attribute [local instance] FractionRing.liftAlgebra

variable (S A : Type) [CommRing S] [IsDomain S] [CommRing A] [IsDomain A]
  [Algebra S A] [Module.IsTorsionFree S A] [Module.Finite S A]

/-- Restrict a basis of Frac(A) over Frac(S) to A, then clear
denominators at a finite set of S-module generators of A. -/
theorem embed_finite :
    ∃ f : A →ₗ[S] (Fin (Module.finrank (FractionRing S) (FractionRing A)) → S),
      Function.Injective f := by
  let K := FractionRing S
  let E := FractionRing A
  have : Algebra.IsIntegral S A := Algebra.IsIntegral.of_finite _ _
  let b := (Module.finBasis K E).equivFun
  let i := (IsScalarTower.toAlgHom S A E).toLinearMap
  exact clear_coordinates ((b.toLinearMap.restrictScalars S).comp i)
    (b.injective.comp (IsFractionRing.injective A E))

omit [Module.Finite S A] in
/-- A family of r linearly independent elements of A gives the other
embedding. The two maps need not be inverses. -/
theorem embed_free :
    ∃ f : (Fin (Module.finrank (FractionRing S) (FractionRing A)) → S) →ₗ[S] A,
      Function.Injective f := by
  rw [IsFractionRing.finrank_eq S (FractionRing S) A (FractionRing A)]
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (le_refl (Module.finrank S A))
  exact ⟨Fintype.linearCombination S v, hv.fintypeLinearCombination_injective⟩

end XXZ.Step37.WeightedMap
