import XXZ.PhaseFourHardyLift

/-! The centre of the space of equivariant sections. An orthogonal
projection gives a lift with exactly the original physical norm, even
though the finite products of intertwiners need not be well conditioned. -/
noncomputable section
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder
namespace XXZ.Step65.Hardy
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {J M S : H →L[ℂ] H}

open Matrix
variable {ι : Type} [Fintype ι]

structure Sections (H ι : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] where
  form : H →L[ℂ] H
  hermitian : IsSelfAdjoint form
  invertible : IsUnit form
  up : H →L[ℂ] H
  down : H →L[ℂ] H
  left : Function.LeftInverse down up
  bounded : ‖down‖ ≤ 1
  adj : form * down = star down * form
  P : Submodule ℂ H
  N : Submodule ℂ H
  closed : IsClosed (N : Set H)
  sub : N ≤ P
  read : H →ₗ[ℂ] (ι → ℂ)
  onto : ∀ v, ∃ x ∈ P, read x = v
  vanish : ∀ x ∈ P, read x = 0 ↔ x ∈ N
  divide : ∀ x ∈ N, ∃ y ∈ P, up y = x
  center : ∀ x ∈ P, ∀ y ∈ P, ⟪x,form y⟫ = (star (read x)) ⬝ᵥ read y
  annihilator : ∀ y, (∀ x ∈ N, ⟪x,form y⟫ = 0) → y ∈ P

namespace Sections
variable (s : Sections H ι)

theorem good (v : ι → ℂ) : ∃ x ∈ s.P, s.read x = v ∧ s.form x=CFC.abs s.form x := by
  obtain ⟨t,ht,he⟩ := s.onto v
  have hp : ∀ x ∈ s.P, 0 ≤ (⟪x,s.form x⟫).re := by
    intro x hx
    rw [s.center _ hx _ hx,dotProduct,Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re]
      exact Complex.normSq_nonneg _
  obtain ⟨x,hx,hv,hh⟩ := lift s.hermitian s.invertible _ _ s.closed s.sub hp s.annihilator ht
  have h := (s.vanish _ (s.P.sub_mem ht hx)).mpr hv
  rw [map_sub,he,sub_eq_zero] at h
  exact ⟨x,hx,h.symm,hh⟩

def test (x : H) : H →ₗ[ℂ] ℂ :=
  ((innerSL ℂ x).comp s.form).toLinearMap

set_option maxHeartbeats 900000 in
theorem paired {x : H} (h : s.form x=CFC.abs s.form x) (y : H) :
    s.test x y = ⟪CFC.sqrt (CFC.abs s.form) x,CFC.sqrt (CFC.abs s.form) y⟫ := by
  refine Eq.trans ?_ (inner_root (CFC.abs_nonneg s.form) x y).symm
  change ⟪x,s.form y⟫ = _
  have hs := s.hermitian.star_eq
  have ha := (CFC.abs_nonneg s.form).star_eq
  rw [ContinuousLinearMap.star_eq_adjoint] at hs ha
  rw [←ContinuousLinearMap.adjoint_inner_left,hs,h,←ContinuousLinearMap.adjoint_inner_left,ha]

theorem unit {x : H} (h : s.form x=CFC.abs s.form x) (hc : s.test x x = 1) :
    ‖CFC.sqrt (CFC.abs s.form) x‖ = 1 := by
  rw [s.paired h] at hc
  have ht := congrArg Complex.re hc
  rw [Complex.one_re] at ht
  have h₁ : ‖CFC.sqrt (CFC.abs s.form) x‖^2 = (1:ℝ) := (inner_self_eq_norm_sq (𝕜:=ℂ) (CFC.sqrt (CFC.abs s.form) x)).symm.trans ht
  nlinarith [norm_nonneg (CFC.sqrt (CFC.abs s.form) x)]

theorem estimate {x y : H} {b : ℂ} (h : s.form x=CFC.abs s.form x) (hc : s.test x x = 1)
    (hm : s.form * M = star M * s.form) (he : M x = b • x + s.up y) :
    ‖s.test x y‖ ≤ ‖M‖ + ‖b‖ := by
  let T := CFC.sqrt (CFC.abs s.form)
  have ht : ‖T x‖=1 := s.unit h hc
  have hn : ‖T (M x)‖ ≤ ‖M‖ := by
    simpa only [ht,mul_one] using (show ‖T (M x)‖ ≤ ‖M‖ * ‖T x‖ from
      metric s.hermitian hm (CFC.abs_nonneg _) (abs_square s.hermitian) x)
  have hy : ‖T y‖ ≤ ‖T (s.up y)‖ := by
    have ha := metric s.hermitian s.adj (CFC.abs_nonneg _) (abs_square s.hermitian) (s.up y)
    rw [s.left y] at ha
    exact ha.trans (mul_le_of_le_one_left (norm_nonneg _) s.bounded)
  rw [s.paired h]
  refine (norm_inner_le_norm _ _).trans ?_
  change ‖T x‖ * ‖T y‖ ≤ _
  rw [ht,one_mul]
  apply hy.trans
  rw [eq_sub_of_add_eq' he.symm,map_sub,map_smul]
  exact (norm_sub_le _ _).trans (by rw [norm_smul,ht,mul_one];gcongr)

end Sections
end XXZ.Step65.Hardy
end
