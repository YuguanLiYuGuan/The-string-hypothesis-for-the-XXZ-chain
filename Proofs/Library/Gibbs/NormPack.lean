import AnnalsGibbs.NormScalarDual

/-! Change of basis at D=m+1, including [m+1]=0. The weight at index
k ≤ m divides only by [m], …, [m-k+1]. The continuity argument adapts
XXZ.PhaseFourSiteStripPaths.wt_continuous to this range. The inverse is
the one used in XXZ.PhaseFourSiteStripProjection.pack_bijective. The
intertwining identity is ScalarQuotient.combined_pack_interior. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Interior
open Matrix
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 800000

variable {m k n : ℕ} {η : ℂ}

theorem wt_continuousAt {T : Type} [TopologicalSpace T] {α : T → ℂ} {s : T}
    (ha : Continuous α) (hp : Product.ScalarQuotient.Interior m (α s)) (hk : k ≤ m) :
    ContinuousAt (fun t => wt m (α t) k) s := by
  induction k with
  | zero => exact continuousAt_const
  | succ k ih =>
    simp only [wt]
    exact ((ih (by omega)).neg.mul (p_continuous ha _).continuousAt).div
      (p_continuous ha _).continuousAt (hp _ (by omega) (by omega))

theorem pack_bijective (hp : Product.ScalarQuotient.Interior m η) :
    Function.Bijective (pack m η) := by
  constructor
  · intro A B he
    ext i j
    have ht := congrFun he (i,j.rev)
    simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Fin.rev_rev] at ht
    exact mul_right_cancel₀ (Product.ScalarQuotient.wt_ne_interior hp (show j.val ≤ m by omega)) ht
  intro f
  refine ⟨Matrix.of fun i j => f (i,j.rev) / wt m η j.val,?_⟩
  funext q
  obtain ⟨i,j⟩ := q
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Fin.rev_rev,
    div_mul_cancel₀ _ (Product.ScalarQuotient.wt_ne_interior hp (show j.rev.val ≤ m by omega))]

def changeOfBasis (hp : Product.ScalarQuotient.Interior m η) :
    EndSpace m ≃ₗ[ℂ] Before m :=
  LinearEquiv.ofBijective (pack m η) (Interior.pack_bijective hp)

theorem changeOfBasis_conj (hp : Product.ScalarQuotient.Interior m η)
    (v : ℂ) (x y : Bits n) :
    (combined m m η v x y).toLin' = (changeOfBasis hp).conj (word m η v x y) := by
  apply LinearMap.ext
  intro z
  obtain ⟨A,rfl⟩ := (changeOfBasis hp).surjective z
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact Product.ScalarQuotient.combined_pack_interior hp v x y A

#print axioms wt_continuousAt
#print axioms pack_bijective
#print axioms changeOfBasis_conj
end XXZ.AnnalsGibbs.Inversion.Reorder.Interior
end
