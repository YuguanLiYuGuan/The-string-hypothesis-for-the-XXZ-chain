import XXZ.FcJetDirection

/-! A separate signed cycle for every coefficient direction suffices
for local injectivity at the homogeneous joint value. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem fc_inverse_directions (P : κ → FcExpr κ) (b : κ → ℂ)
    (h : ∀ i : κ, HasStrictFDerivAt (fcValues P) (fderiv ℂ (fcValues P) b) b ∧
      ∃ w, fderiv ℂ (fcValues P) b w = Pi.single i (-1)) :
    ∃ U ∈ 𝓝 b, Set.InjOn (fcValues P) U := by
  cases isEmpty_or_nonempty κ with
  | inl hi => exact ⟨Set.univ,Filter.univ_mem,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  | inr hi =>
    obtain ⟨i⟩ := hi
    have hd := (h i).1
    choose w hw using fun j => (h j).2
    let J := fderiv ℂ (fcValues P) b
    have hJ : Function.Surjective J.toLinearMap := by
      intro v
      refine ⟨∑ j, (-v j) • w j,?_⟩
      change fderiv ℂ (fcValues P) b _ = _
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl (g := fun j => Pi.single j (v j)) ?_)
        (Finset.univ_sum_single v)
      intro j _
      rw [map_smul,hw]
      ext k
      by_cases he : k = j <;> simp [he]
    let e := ContinuousLinearEquiv.ofBijective J
      (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hJ))
      (LinearMap.range_eq_top.mpr hJ)
    have he : HasStrictFDerivAt (fcValues P) (e : (κ → ℂ) →L[ℂ] (κ → ℂ)) b := by
      unfold e
      rw [ContinuousLinearEquiv.coe_ofBijective]
      exact hd
    let U := {x | he.localInverse (fcValues P) e b (fcValues P x) = x}
    refine ⟨U,he.eventually_left_inverse,?_⟩
    intro x hx y hy hxy
    exact hx.symm.trans ((congrArg (he.localInverse (fcValues P) e b) hxy).trans hy)

end XXZ.Step37
