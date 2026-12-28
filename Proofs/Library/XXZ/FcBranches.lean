import XXZ.FcLift
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/-! From the generic rank to distinct points in a fibre, in characteristic
zero. The source is finite over the subalgebra of output coefficients.
All embeddings specialize together from an integral extension. -/
noncomputable section
namespace XXZ.Step37.WeightedMap
open scoped nonZeroDivisors

section
variable {S A T : Type} [CommRing S] [IsDomain S] [CommRing A] [CommRing T] [IsDomain T]
  [Algebra S A] [Algebra S T] [Algebra.IsIntegral S T]

omit [IsDomain S] [Algebra.IsIntegral S T] in
private theorem separating {ι : Type} [Fintype ι] (φ : ι → A →ₐ[S] T) (hφ : Function.Injective φ) :
    ∃ b : T, b ≠ 0 ∧ ∀ ψ : T →+* ℂ, ψ b ≠ 0 →
      Function.Injective (fun i => ψ.comp (φ i).toRingHom) := by
  classical
  let J := {p : ι × ι // p.1 ≠ p.2}
  have hpair (j : J) : ∃ a : A, φ j.val.1 a - φ j.val.2 a ≠ 0 := by
    by_contra! h
    exact j.property (hφ (AlgHom.ext fun a => sub_eq_zero.mp (h a)))
  choose a ha using hpair
  refine ⟨∏ j : J, (φ j.val.1 (a j) - φ j.val.2 (a j)),
    Finset.prod_ne_zero_iff.mpr (fun j _ => ha j), ?_⟩
  intro ψ h i k he
  by_contra hh
  let j : J := ⟨(i,k),hh⟩
  rw [map_prod] at h
  have hx := Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _)
  rw [map_sub] at hx
  exact hx (sub_eq_zero.mpr (DFunLike.congr_fun he (a j)))

theorem separating_base {ι : Type} [Fintype ι] (φ : ι → A →ₐ[S] T) (hφ : Function.Injective φ) :
    ∃ b : S, b ≠ 0 ∧ ∀ ψ : T →+* ℂ, ψ (algebraMap S T b) ≠ 0 →
      Function.Injective (fun i => ψ.comp (φ i).toRingHom) := by
  obtain ⟨b,hb,hu⟩ := separating φ hφ
  obtain ⟨d,hd,hdiv⟩ := (Algebra.IsIntegral.isIntegral (R := S) b).isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hb)
  exact ⟨d,hd,fun ψ h => hu ψ (fun e => h (zero_dvd_iff.mp (e ▸ map_dvd ψ hdiv)))⟩

end

section
variable (S A K E Ω : Type) [CommRing S] [IsDomain S] [CommRing A] [IsDomain A]
    [Field K] [Field E] [Field Ω] [Algebra S A] [Algebra S K] [Algebra A E]
    [Algebra S E] [Algebra K E] [IsScalarTower S A E] [IsScalarTower S K E]
    [Algebra K Ω] [Algebra S Ω] [IsScalarTower S K Ω]
    [IsFractionRing A E] [Algebra.IsIntegral S A]

def branch (φ : E →ₐ[K] Ω) : A →ₐ[S] integralClosure S Ω :=
  ((φ.restrictScalars S).comp (IsScalarTower.toAlgHom S A E)).codRestrict
    (integralClosure S Ω) (fun a => (Algebra.IsIntegral.isIntegral (R := S) a).map _)

omit [IsDomain S] [IsDomain A] in
theorem branch_injective : Function.Injective (branch S A K E Ω) := by
  intro ψ φ he
  have hh : ψ.toRingHom = φ.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro a
    exact congrArg Subtype.val (DFunLike.congr_fun he a)
  exact AlgHom.ext fun z => DFunLike.congr_fun hh z

end

attribute [local instance] FractionRing.liftAlgebra

section
variable (S A : Type) [CommRing S] [IsDomain S] [CommRing A] [IsDomain A]
  [CharZero S] [Algebra S A] [Module.IsTorsionFree S A] [Module.Finite S A]

abbrev genericRank := Module.finrank (FractionRing S) (FractionRing A)

theorem embeddings :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : Algebra S T)
      (_ : FaithfulSMul S T) (_ : Algebra.IsIntegral S T),
      ∃ φ : Fin (genericRank S A) → A →ₐ[S] T, Function.Injective φ := by
  let K := FractionRing S
  let E := FractionRing A
  let Ω := AlgebraicClosure K
  have : FaithfulSMul S Ω := (faithfulSMul_iff_algebraMap_injective S Ω).mpr
    ((algebraMap K Ω).injective.comp (IsFractionRing.injective S K))
  have : Algebra.IsIntegral S A := Algebra.IsIntegral.of_finite _ _
  let e : (E →ₐ[K] Ω) ≃ Fin (genericRank S A) :=
    Fintype.equivFinOfCardEq (AlgHom.card K E Ω)
  exact ⟨integralClosure S Ω,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,_,(branch_injective S A K E Ω).comp e.symm.injective⟩
end

end XXZ.Step37.WeightedMap
