import XXZ.FcCoordinate
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp
open MvPolynomial

/-! Lifting complex points of a finite map. Used for the free-end
Wronskian morphism in finite.tex, Degree and generic realization. -/
noncomputable section
namespace XXZ.Step37.WeightedMap
section
variable (S T : Type*) [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
  [Algebra S T] [IsScalarTower ℂ S T] [FaithfulSMul S T] [Algebra.IsIntegral S T]

/-- Lying over, with preservation of the given map to the ground field. -/
theorem lift (y : S →ₐ[ℂ] ℂ) :
    ∃ z : T →ₐ[ℂ] ℂ, ∀ s, z (algebraMap S T s) = y s := by
  have hy : Function.Surjective y := fun c => ⟨algebraMap ℂ S c, y.commutes c⟩
  let : (RingHom.ker y).IsMaximal := RingHom.ker_isMaximal_of_surjective y hy
  obtain ⟨I,hI,hunder⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := T) (RingHom.ker y) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective S T)]
      exact bot_le)
  let : Field (T ⧸ I) := Ideal.Quotient.field I
  have hsq : (algebraMap ℂ (T ⧸ I)).comp y.toRingHom =
      (Ideal.Quotient.mk I).comp (algebraMap S T) := by
    ext s
    change Ideal.Quotient.mk I (algebraMap ℂ T (y s)) = _
    rw [RingHom.comp_apply, Ideal.Quotient.eq, IsScalarTower.algebraMap_apply ℂ S T,
      ← map_sub]
    change algebraMap ℂ S (y s) - s ∈ I.under S
    rw [hunder,RingHom.mem_ker,map_sub,y.commutes]
    exact sub_self _
  have : Algebra.IsAlgebraic ℂ (T ⧸ I) := by
    rw [Algebra.isAlgebraic_iff_isIntegral]
    constructor
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact IsIntegral.map_of_comp_eq _ _ hsq (Algebra.IsIntegral.isIntegral b)
  let z : (T ⧸ I) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨z.comp (Ideal.Quotient.mkₐ ℂ I),fun s => ?_⟩
  change z (((Ideal.Quotient.mk I).comp (algebraMap S T)) s) = y s
  rw [← hsq, RingHom.comp_apply, z.commutes]
  rfl

end

variable {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℂ)

abbrev ring := Algebra.adjoin ℂ (Set.range f)

theorem independent [Module.Finite (ring f) (MvPolynomial σ ℂ)] :
    AlgebraicIndependent ℂ f := by
  have : Algebra.IsIntegral (ring f) (MvPolynomial σ ℂ) := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsAlgebraic (ring f) (MvPolynomial σ ℂ) := Algebra.IsIntegral.isAlgebraic
  apply (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ f _).1
  simp [MvPolynomial.trdeg_of_isDomain]

/-- A value of the outputs specifies a complex point of the output ring. -/
def value (h : AlgebraicIndependent ℂ f) (y : σ → ℂ) : ring f →ₐ[ℂ] ℂ :=
  (aeval y).comp h.aevalEquiv.symm.toAlgHom

omit [Fintype σ] in
theorem value_at (h : AlgebraicIndependent ℂ f) (y : σ → ℂ) (i : σ) :
    value f h y (⟨f i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : ring f) = y i := by
  have he : (⟨f i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : ring f) =
      h.aevalEquiv (X i) := by
    apply Subtype.ext
    exact (h.algebraMap_aevalEquiv (X i) |>.trans (aeval_X _ _)).symm
  rw [he]
  simp [value]

theorem surjective [Module.Finite (ring f) (MvPolynomial σ ℂ)] (y : σ → ℂ) :
    ∃ x : σ → ℂ, ∀ i, eval x (f i) = y i := by
  have h := independent f
  have : Algebra.IsIntegral (ring f) (MvPolynomial σ ℂ) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨g,hg⟩ := lift (ring f) (MvPolynomial σ ℂ) (value f h y)
  let x : σ → ℂ := fun i => g (X i)
  have he : aeval x = g := MvPolynomial.algHom_ext fun i => (aeval_X _ i)
  refine ⟨x,fun i => ?_⟩
  rw [← aeval_eq_eval, he]
  exact (hg ⟨f i, Algebra.subset_adjoin (Set.mem_range_self i)⟩).trans (value_at f h y i)

end XXZ.Step37.WeightedMap

namespace XXZ.Step37.FcWronskian

theorem coordinates_independent (n : ℕ) {η : ℝ} (hη : 0 < η) :
    AlgebraicIndependent ℂ (coordinate (n := n) (Complex.cosh η)) := by
  have := finite_coordinate_ring n hη
  exact WeightedMap.independent _

theorem mapCoeff_surjective (n : ℕ) {η : ℝ} (hη : 0 < η) :
    Function.Surjective (mapCoeff n (Complex.cosh η)) := by
  have := finite_coordinate_ring n hη
  intro y
  obtain ⟨x,hx⟩ := WeightedMap.surjective (coordinate (Complex.cosh η)) y
  exact ⟨x,funext fun i => (coordinate_eval _ _ _).symm.trans (hx i)⟩
end XXZ.Step37.FcWronskian
