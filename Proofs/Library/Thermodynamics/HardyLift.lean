import XXZ.PhaseFourHardyProject

/-! A minimal representative is fixed by the sign of J.
Only nonnegativity on analytic sections and the reflected annihilator
of the sections vanishing at the centre enter this argument. -/
noncomputable section
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder
namespace XXZ.Step65.Hardy
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {J M S : H →L[ℂ] H}


theorem inner_root (hS : 0 ≤ S) (x y : H) :
    ⟪CFC.sqrt S x, CFC.sqrt S y⟫ = ⟪x, S y⟫ := by
  have h := (CFC.sqrt_nonneg S).star_eq
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  rw [←ContinuousLinearMap.adjoint_inner_left,h]
  change ⟪CFC.sqrt S (CFC.sqrt S x),y⟫ = _
  change ⟪(CFC.sqrt S * CFC.sqrt S) x,y⟫ = _
  rw [CFC.sqrt_mul_sqrt_self _ hS]
  have hs := hS.star_eq
  rw [ContinuousLinearMap.star_eq_adjoint] at hs
  rw [←ContinuousLinearMap.adjoint_inner_left,hs]

theorem abs_square (hJ : IsSelfAdjoint J) : CFC.abs J * CFC.abs J = J*J := by
  rw [CFC.abs_mul_abs,hJ.star_eq]

theorem agree (hJ : IsSelfAdjoint J) (hu : IsUnit J)
    (P : Submodule ℂ H) (hp : ∀ x ∈ P, 0 ≤ (⟪x,J x⟫).re)
    {x y : H} (hx : x ∈ P) (hy : y ∈ P) (h : J y=CFC.abs J x) : y=x := by
  let U := CFC.abs J
  have hU : 0 ≤ U := CFC.abs_nonneg _
  have hsq : U*U=J*J := abs_square hJ
  have h₁ : J x = U y := by
    apply (unit_bijective hu).1
    have he : U*J=J*U := (CFC.commute_abs_self J hJ.isStarNormal).eq
    change (J*J) x = (J*U) y
    rw [←hsq,←he]
    exact congrArg U h.symm
  have h₂ : J (y-x) = -(U (y-x)) := by rw [map_sub,map_sub,h,h₁,neg_sub]
  have h₃ := hp _ (P.sub_mem hy hx)
  rw [h₂,inner_neg_right,Complex.neg_re,←inner_root hU] at h₃
  have h₄ : (⟪CFC.sqrt U (y-x),CFC.sqrt U (y-x)⟫).re = ‖CFC.sqrt U (y-x)‖^2 :=
    inner_self_eq_norm_sq (𝕜:=ℂ) (CFC.sqrt U (y-x))
  rw [h₄] at h₃
  have hh : ‖CFC.sqrt U (y-x)‖=0 := by nlinarith
  apply sub_eq_zero.mp
  apply (unit_bijective (sqrt_unit hU (square_unit hu hsq))).1
  rw [map_zero]
  exact norm_eq_zero.mp hh

theorem lift (hJ : IsSelfAdjoint J) (hu : IsUnit J)
    (P N : Submodule ℂ H) (hc : IsClosed (N : Set H)) (hn : N ≤ P)
    (hp : ∀ x ∈ P, 0 ≤ (⟪x,J x⟫).re)
    (ha : ∀ y, (∀ z ∈ N, ⟪z,J y⟫ = 0) → y ∈ P)
    {v : H} (hv : v ∈ P) : ∃ x ∈ P, v-x ∈ N ∧ J x=CFC.abs J x := by
  have hS := CFC.abs_nonneg J
  obtain ⟨t,ht,he⟩ := project (sqrt_unit hS (square_unit hu (abs_square hJ))) N hc v
  obtain ⟨y,hy⟩ := (unit_bijective hu).2 (CFC.abs J (v-t))
  have hh : y ∈ P := by
    apply ha
    intro z hz
    rw [hy,← inner_root hS]
    exact he z hz
  have hm := P.sub_mem hv (hn ht)
  exact ⟨_,hm,by rw [sub_sub_cancel]; exact ht,(agree hJ hu P hp hm hh hy) ▸ hy⟩

end XXZ.Step65.Hardy
end
