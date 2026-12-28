import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! A stationary parameter projection and a moving eigenvalue give a Jordan chain.
The derivative hypotheses refer to an actual local eigenvector equation. -/

namespace XXZ

/-- A Jordan chain of length two for `T` at `μ`, with nonzero eigenvector `v`. -/
def HasJordanChain {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V → V) (μ : ℂ) : Prop :=
  ∃ v w : V, v ≠ 0 ∧ T v = μ • v ∧ T w = μ • w + v

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A generalized eigenvector of rank exactly two is equivalent to a Jordan chain. -/
theorem hasJordanChain_iff_shift_squared (T : V →ₗ[ℂ] V) (μ : ℂ) :
    HasJordanChain T μ ↔ ∃ w : V,
      (T - μ • (LinearMap.id : V →ₗ[ℂ] V) : V →ₗ[ℂ] V) w ≠ 0 ∧
      (T - μ • (LinearMap.id : V →ₗ[ℂ] V) : V →ₗ[ℂ] V) ((T - μ • (LinearMap.id : V →ₗ[ℂ] V) : V →ₗ[ℂ] V) w) = 0 := by
  constructor
  · rintro ⟨v, w, hv, hTv, hTw⟩
    have hw : (T - μ • (LinearMap.id : V →ₗ[ℂ] V) : V →ₗ[ℂ] V) w = v := by
      simp [LinearMap.sub_apply, hTw]
    exact ⟨w, hw ▸ hv, by simp [hw, LinearMap.sub_apply, hTv]⟩
  · rintro ⟨w, hw, hww⟩
    refine ⟨(T - μ • (LinearMap.id : V →ₗ[ℂ] V) : V →ₗ[ℂ] V) w, w, hw, ?_, ?_⟩
    · exact sub_eq_zero.mp hww
    · simp [LinearMap.sub_apply]

end Algebra

section Annihilator

open Polynomial Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A length-two Jordan chain forces `(X - C μ)^2` to divide *every* annihilating polynomial. -/
theorem sq_dvd_of_hasJordanChain {T : Module.End ℂ V} {μ : ℂ}
    {p : Polynomial ℂ} (hc : HasJordanChain T μ) (hp : aeval T p = 0) :
    (X - C μ) * (X - C μ) ∣ p := by
  obtain ⟨v, w, hv, hev, hgw⟩ := hc
  have hTv : T.HasEigenvector μ v := ⟨Module.End.mem_eigenspace_iff.mpr hev, hv⟩
  have hroot : p.IsRoot μ := by
    apply Or.resolve_right _ hv
    apply smul_eq_zero.mp
    rw [← Module.End.aeval_apply_of_hasEigenvector hTv, hp, LinearMap.zero_apply]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hact : (aeval T (X - C μ)) w = v := by
    simp [Module.algebraMap_end_apply, hgw]
  have heval : aeval T q v = 0 := by
    rw [hq, mul_comm, map_mul] at hp
    have hh := congrArg (fun A : Module.End ℂ V => A w) hp
    simpa only [Module.End.mul_apply, hact, LinearMap.zero_apply] using hh
  have hqr : q.IsRoot μ := by
    rw [Module.End.aeval_apply_of_hasEigenvector hTv] at heval
    exact (smul_eq_zero.mp heval).resolve_right hv
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hqr
  exact ⟨s, by simp [hq, hs, mul_assoc]⟩

/-- The existence of any separable annihilating polynomial rules out a Jordan chain. -/
theorem not_hasJordanChain_of_separable_annihilator {T : Module.End ℂ V}
    {p : Polynomial ℂ} (hp : aeval T p = 0) (hsep : p.Separable) (μ : ℂ) :
    ¬ HasJordanChain T μ := fun hc =>
  not_isUnit_X_sub_C μ (isUnit_of_self_mul_dvd_separable hsep (sq_dvd_of_hasJordanChain hc hp))

end Annihilator

section Differentiation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Differentiate the local eigenvector equation at a stationary parameter value. -/
theorem eigenvector_deriv_at_critical_parameter
    {H : ℂ → V →L[ℂ] V} {d energy : ℂ → ℂ} {ψ : ℂ → V}
    {a slope : ℂ} {ψ' : V} (hH : DifferentiableAt ℂ H (d a))
    (hd : HasDerivAt d 0 a) (hE : HasDerivAt energy slope a)
    (hψ : HasDerivAt ψ ψ' a)
    (hlocal : (fun t => H (d t) (ψ t)) =ᶠ[nhds a] (fun t => energy t • ψ t)) :
    H (d a) ψ' = energy a • ψ' + slope • ψ a := by
  have hHd : HasDerivAt (H ∘ d) 0 a := by
    simpa using hH.hasFDerivAt.comp_hasDerivAt a hd
  have hleft := hHd.clm_apply hψ
  have hright := (hE.smul hψ).congr_of_eventuallyEq hlocal
  simpa using hleft.unique hright

/-- A nonzero energy slope produces a genuine rank-two generalized eigenvector. -/
theorem hasJordanChain_of_critical_parameter
    {H : ℂ → V →L[ℂ] V} {d energy : ℂ → ℂ} {ψ : ℂ → V}
    {a slope : ℂ} {ψ' : V} (hH : DifferentiableAt ℂ H (d a))
    (hd : HasDerivAt d 0 a) (hE : HasDerivAt energy slope a)
    (hψ : HasDerivAt ψ ψ' a)
    (hlocal : (fun t => H (d t) (ψ t)) =ᶠ[nhds a] (fun t => energy t • ψ t))
    (hslope : slope ≠ 0) (hv : ψ a ≠ 0) : HasJordanChain (H (d a)) (energy a) := by
  refine ⟨slope • ψ a, ψ', smul_ne_zero hslope hv, ?_,
    eigenvector_deriv_at_critical_parameter hH hd hE hψ hlocal⟩
  have hval : H (d a) (ψ a) = energy a • ψ a := hlocal.eq_of_nhds
  rw [map_smul, hval, smul_comm]

end Differentiation

open scoped InnerProductSpace
section Adjoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A symmetric linear operator on a complex inner product space admits no Jordan chain. -/
theorem not_hasJordanChain_of_isSymmetric {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric)
    (μ : ℂ) : ¬ HasJordanChain T μ := by
  rintro ⟨v, w, hv, hTv, hTw⟩
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  have he := hT v v
  rw [hTv, inner_smul_left, inner_smul_right] at he
  have hreal := mul_right_cancel₀ hvv he
  have hw := hT w v
  rw [hTw, hTv, inner_add_left, inner_smul_left, inner_smul_right, hreal] at hw
  exact hvv (add_eq_left.mp hw)

end Adjoint

end XXZ
