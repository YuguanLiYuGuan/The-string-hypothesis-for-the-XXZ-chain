import StringsIX.ClusterIXPerron
import StringsIX.ClusterIXProjection
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Adapted from the pinned S8 source StringsIX/CompactIXRoot.lean.
The scalar equation now gives analytic dependence on the full operator.
We use Mathlib v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Apache-2.0), Analysis/Calculus/ImplicitContDiff.lean at order ω.

Continue the simple eigenvalue of the transfer operator from one
value of the field. For an operator A and scalar t, write
R = (t - A + P)⁻¹. A scalar equation gives u(Rv) = 1 and hence
A(Rv) = t Rv. At the centre A=T the scalar equation is just t=1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 620000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Transfer E}

def germModified (F : Transfer E) (A : (E →L[ℂ] E)) (t : ℂ) : (E →L[ℂ] E) := t • (1 : (E →L[ℂ] E)) - A + F.P

def germModifiedInv (F : Transfer E) (A : (E →L[ℂ] E)) (t : ℂ) : (E →L[ℂ] E) :=
  Ring.inverse (germModified F A t)

variable {A : (E →L[ℂ] E)} {t : ℂ}

theorem germModified_apply (F : Transfer E) (A : (E →L[ℂ] E)) (t : ℂ) (x : E) :
    germModified F A t x = t • x - A x + F.P x := by
  simp [germModified]

theorem germModified_cancel (h : IsUnit (germModified F A t)) (x : E) :
    germModified F A t (germModifiedInv F A t x) = x := by
  rw [←mul_apply_eq_comp,germModifiedInv,Ring.mul_inverse_cancel _ h]
  rfl

theorem germModified_cancel' (h : IsUnit (germModified F A t)) (x : E) :
    germModifiedInv F A t (germModified F A t x) = x := by
  rw [←mul_apply_eq_comp,germModifiedInv,Ring.inverse_mul_cancel _ h]
  rfl

namespace Perron

def germEquation (h : Perron F) (y : (E →L[ℂ] E) × ℂ) : ℂ :=
  y.2 + h.u ((F.T - y.1) (germModifiedInv F y.1 y.2 h.v))

theorem germ_center (h : Perron F) (t : ℂ) : h.germEquation (F.T,t) = t := by
  simp [germEquation]

variable [CompleteSpace E]

theorem germ_smooth (h : Perron F) :
    ContDiffAt ℂ ω h.germEquation (F.T,1) := by
  let M (y : (E →L[ℂ] E) × ℂ) := germModified F y.1 y.2
  have hm : ContDiffAt ℂ ω M (F.T,1) := by
    unfold M germModified
    fun_prop
  have hi : IsUnit (M (F.T,1)) := by simpa [M,germModified] using projection_unit h.gap
  have hr : ContDiffAt ℂ ω Ring.inverse (M (F.T,1)) := by
    obtain ⟨u,hu⟩ := hi
    rw [←hu]
    exact contDiffAt_ringInverse ℂ u
  have hc : ContDiffAt ℂ ω (fun y : (E →L[ℂ] E) × ℂ => germModifiedInv F y.1 y.2) (F.T,1) :=
    hr.comp _ hm
  have hs : ContDiffAt ℂ ω (fun y : (E →L[ℂ] E) × ℂ => F.T-y.1) (F.T,1) :=
    contDiffAt_const.sub contDiffAt_fst
  exact contDiffAt_snd.add (h.u.contDiff.contDiffAt.comp _
    (hs.clm_apply (hc.clm_apply contDiffAt_const)))

theorem analytic_eigenvalue (h : Perron F) :
    ∃ t : (E →L[ℂ] E) → ℂ, t F.T = 1 ∧ AnalyticAt ℂ t F.T ∧ ∀ᶠ A in 𝓝 F.T,
      ContinuousAt t A ∧ h.germEquation (A,t A) = 1 := by
  have hw : (ω : ℕ∞ω) ≠ 0 := by simp
  let p : (E →L[ℂ] E) × ℂ := (F.T,1)
  let D := fderiv ℂ h.germEquation p
  have hd : HasFDerivAt h.germEquation D p :=
    (h.germ_smooth.differentiableAt hw).hasFDerivAt
  have hh : HasFDerivAt (fun t : ℂ => h.germEquation (F.T,t))
      (D.comp (ContinuousLinearMap.inr ℂ (E →L[ℂ] E) ℂ)) 1 :=
    hd.comp (1:ℂ) (hasFDerivAt_prodMk_right _ _)
  have he : (D.comp (ContinuousLinearMap.inr ℂ (E →L[ℂ] E) ℂ)).IsInvertible := by
    rw [show (fun t : ℂ => h.germEquation (F.T,t)) = id from funext h.germ_center] at hh
    rw [hh.unique (hasFDerivAt_id _)]
    exact ⟨ContinuousLinearEquiv.refl ℂ ℂ,rfl⟩
  let t := h.germ_smooth.implicitFunction hw he
  have ht : ContDiffAt ℂ ω t F.T := h.germ_smooth.contDiffAt_implicitFunction hw he
  refine ⟨t,h.germ_smooth.implicitFunction_apply_self hw he,ht.analyticAt,?_⟩
  filter_upwards [ht.analyticAt.eventually_analyticAt,
    h.germ_smooth.eventually_apply_implicitFunction hw he] with A ha hb
  exact ⟨ha.continuousAt,hb.trans (h.germ_center 1)⟩

omit [CompleteSpace E] in
theorem germ_normalized (h : Perron F) (hi : IsUnit (germModified F A t))
    (ht : t ≠ 0) (he : h.germEquation (A,t) = 1) :
    h.u (germModifiedInv F A t h.v) = 1 := by
  let x := germModifiedInv F A t h.v
  have hv : germModified F A t x = h.v := germModified_cancel hi h.v
  have hu := congrArg h.u hv
  rw [germModified_apply,h.projection,map_add,map_sub,map_smul,map_smul,
    h.normalized,smul_eq_mul,smul_eq_mul,mul_one] at hu
  change t + h.u ((F.T - A) x) = 1 at he
  rw [sub_apply,map_sub,h.left] at he
  apply mul_left_cancel₀ ht
  change t * h.u x = t * 1
  linear_combination hu - he

end Perron
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
