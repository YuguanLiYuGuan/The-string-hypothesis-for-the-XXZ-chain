import XXZ.FcBranches

/-! Simultaneous specialization of the different field embeddings.
A single nonzero polynomial excludes their coincidences and the image
of any prescribed proper algebraic condition on the inputs. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step37.WeightedMap

variable {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℂ)
local notation "A" => MvPolynomial σ ℂ

/-- A polynomial nonzero on a principal open set in the source can be made
nonzero at every point over a principal open set in the target. -/
theorem avoid [Module.Finite (ring f) (A)] {p : A} (hp : p ≠ 0) :
    ∃ b : A, b ≠ 0 ∧ ∀ (y x : σ → ℂ), eval y b ≠ 0 →
      (∀ i, eval x (f i) = y i) → eval x p ≠ 0 := by
  have hi := independent f
  have : Algebra.IsIntegral (ring f) (A) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨s,hs,hdiv⟩ := (Algebra.IsIntegral.isIntegral (R := ring f) p).isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hp)
  refine ⟨hi.aevalEquiv.symm s,(map_ne_zero_iff _ hi.aevalEquiv.symm.injective).mpr hs,?_⟩
  intro y x hb hx h
  have he : (aeval (R := ℂ) x).comp (aeval f) = aeval y := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, aeval_eq_eval,hx]
  have h' := map_dvd (aeval (R := ℂ) x) hdiv
  rw [aeval_eq_eval, h, zero_dvd_iff] at h'
  apply hb
  rw [← aeval_eq_eval, ← he, AlgHom.comp_apply, ← hi.algebraMap_aevalEquiv,
    AlgEquiv.apply_symm_apply, aeval_eq_eval]
  exact h'

section
variable (T : Type) [CommRing T] [IsDomain T] [Algebra (ring f) T]
  [FaithfulSMul (ring f) T] [Algebra.IsIntegral (ring f) T]

omit [Fintype σ] in
private theorem specialize (hi : AlgebraicIndependent ℂ f)
    {ι : Type} [Fintype ι] (φ : ι → (A) →ₐ[ring f] T) (hφ : Function.Injective φ) :
    ∃ b : A, b ≠ 0 ∧ ∀ y : σ → ℂ, eval y b ≠ 0 →
      ∃ x : ι → σ → ℂ, Function.Injective x ∧ ∀ a i, eval (x a) (f i) = y i := by
  let S := ring f
  let : Algebra ℂ T := ((algebraMap S T).comp (algebraMap ℂ S)).toAlgebra
  have : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨s,hs,hsep⟩ := separating_base φ hφ
  refine ⟨hi.aevalEquiv.symm s,(map_ne_zero_iff _ hi.aevalEquiv.symm.injective).mpr hs,?_⟩
  intro y hy
  obtain ⟨ψ,hψ⟩ := lift S T (value f hi y)
  have hn : ψ (algebraMap S T s) ≠ 0 := by
    rw [hψ]
    simpa only [value,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,aeval_eq_eval] using hy
  let g := fun a => ψ.comp ((φ a).restrictScalars ℂ)
  let x := fun a i => g a (X i)
  have he (a) : aeval (x a) = g a := MvPolynomial.algHom_ext fun i => aeval_X _ _
  refine ⟨x,?_,?_⟩
  · intro a b hab
    have h : g a = g b := by rw [← he, ← he, hab]
    apply hsep ψ.toRingHom hn
    exact congrArg AlgHom.toRingHom h
  · intro a i
    let si : S := ⟨f i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
    rw [← aeval_eq_eval,he]
    change ψ (φ a (algebraMap S (A) si)) = _
    rw [(φ a).commutes, hψ]
    exact value_at _ _ _ _

end

theorem generic [Module.Finite (ring f) (A)] :
    ∃ b : A, b ≠ 0 ∧ ∀ y : σ → ℂ, eval y b ≠ 0 →
      ∃ x : Fin (genericRank (ring f) (A)) → σ → ℂ, Function.Injective x ∧
        ∀ a i, eval (x a) (f i) = y i := by
  obtain ⟨T,hT,hD,hA,hF,hI,φ,hφ⟩ := embeddings (ring f) (A)
  exact specialize f T (independent f) φ hφ

end XXZ.Step37.WeightedMap
