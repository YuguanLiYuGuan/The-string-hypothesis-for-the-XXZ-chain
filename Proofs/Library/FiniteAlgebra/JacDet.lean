import XXZ.PhaseThreeJacMap

/-! The determinant comparison in Step 61 §6, with explicit isomorphisms
identifying the two source coordinate spaces and the space of values. -/
noncomputable section
open Module
namespace XXZ.Step61.Chart.Jac
variable {A F B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {f : ℂ × A → F} {α : ℂ} {x : A}

def jac (e : F ≃ₗ[ℂ] A) (f : ℂ × A → F) (p : ℂ × A) : ℂ :=
  LinearMap.det (e.toLinearMap.comp (partialMap f p).toLinearMap)

theorem analytic_jac (e : F ≃ₗ[ℂ] A) (ha : AnalyticAt ℂ f (α,x)) :
    AnalyticAt ℂ (jac e f) (α,x) := by
  let b := Module.finBasis ℂ A
  change AnalyticAt ℂ (fun p => jac e f p) (α,x)
  simp only [jac,←LinearMap.det_toMatrix b,Matrix.det_apply',LinearMap.toMatrix_apply]
  refine Finset.univ.analyticAt_fun_sum fun σ _ =>
    analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun j _ => ?_)
  let l := ((b.coord (σ j)).comp e.toLinearMap).toContinuousLinearMap
  let u := ContinuousLinearMap.apply ℂ F ((0:ℂ),b j)
  exact (l.analyticAt _).comp ((u.analyticAt _).comp ha.fderiv)

theorem jac_ne (e : F ≃ₗ[ℂ] A) (hi : Function.Injective (partialMap f (α,x))) :
    jac e f (α,x) ≠ 0 :=
  fun h => LinearMap.det_eq_zero_iff_ker_ne_bot.mp h
    (LinearMap.ker_eq_bot.mpr (e.injective.comp hi))

theorem factor_det (e : B ≃ₗ[ℂ] A) (v : B ≃ₗ[ℂ] F)
    (s : A →ₗ[ℂ] A) (u p : B →ₗ[ℂ] B) (g : A →ₗ[ℂ] B) (t : A →ₗ[ℂ] F)
    (he : ∀ y : A, t y = v (p (u (g (s y))))) :
    LinearMap.det ((v.symm.trans e).toLinearMap.comp t) =
      LinearMap.det p * LinearMap.det u * LinearMap.det (e.toLinearMap.comp g) *
      LinearMap.det s := by
  have h : (v.symm.trans e).toLinearMap.comp t =
      (e.toLinearMap.comp ((p.comp u).comp e.symm.toLinearMap)).comp
        ((e.toLinearMap.comp g).comp s) := by
    ext y
    simp [he]
  rw [h,LinearMap.det_comp,LinearMap.det_conj,LinearMap.det_comp,LinearMap.det_comp]
  simp only [mul_assoc]

theorem transform (e : B ≃ₗ[ℂ] A) (v : B ≃ₗ[ℂ] F) (b : F)
    (s : A →ₗ[ℂ] A) (u : B →ₗ[ℂ] B) (g : ℂ × A → B) (p : ℂ × B → B)
    (h₁ : AnalyticAt ℂ f (α,x)) (h₂ : AnalyticAt ℂ g (α,s x))
    (h₃ : AnalyticAt ℂ p (α,u (g (α,s x))))
    (he : ∀ y : A, f (α,y) = v (p (α,u (g (α,s y)))) + b) :
    jac (v.symm.trans e) f (α,x) =
      jac (LinearEquiv.refl ℂ B) p (α,u (g (α,s x))) * LinearMap.det u *
      jac e g (α,s x) * LinearMap.det s := by
  have hd := (partial_has h₂).comp (f:=s.toContinuousLinearMap) x
    s.toContinuousLinearMap.hasFDerivAt
  have hu := u.toContinuousLinearMap.hasFDerivAt.comp x hd
  have hp := (partial_has h₃).comp (f:=u.toContinuousLinearMap ∘ (fun y => g (α,y)) ∘ s.toContinuousLinearMap) x hu
  have hv := (v.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp x hp).add_const b
  have ht := partial_has h₁
  rw [show (fun y => f (α,y)) = _ from funext he] at ht
  have hh := ht.unique hv
  exact factor_det e v s u (partialMap p (α,u (g (α,s x)))).toLinearMap
    (partialMap g (α,s x)).toLinearMap (partialMap f (α,x)).toLinearMap
    (fun y => DFunLike.congr_fun hh y)

end XXZ.Step61.Chart.Jac

