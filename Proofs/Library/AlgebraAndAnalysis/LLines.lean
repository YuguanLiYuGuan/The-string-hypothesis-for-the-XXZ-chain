import XXZ.Paper93BLFrame

/-! One common eigenvalue tuple gives one line. Uses Matrix.mulVec_single
and Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_surjective_iff_isUnit
from leanprover-community/mathlib4 (v4.36.0, Apache-2.0). -/
noncomputable section
namespace XXZ.Paper93B.Centre
open Step33 Step37 Step37.FcWronskian Matrix

theorem column_unique {n : ℕ} {Z : FcWronskian.Index n → FcMat n}
    {x : Word n → FcWronskian.Index n → ℂ} {W : FcMat n}
    (hi : Function.Injective x) (hu : IsUnit W.det)
    (he : ∀ j, Z j * W = W * diagonal (fun i => x i j))
    (i : Word n) (r : Word n → ℂ) (hr : ∀ j, Z j *ᵥ r = x i j • r) :
    ∃ c : ℂ, r = c • W.col i := by
  have hw := (Matrix.isUnit_iff_isUnit_det W).mpr hu
  obtain ⟨u,hu'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hw r
  have hs : u = Pi.single i (u i) := by
    funext l
    by_cases h : l = i
    · subst l
      simp
    rw [Pi.single_eq_of_ne h]
    by_contra hne
    apply h
    apply hi
    funext j
    have hj := hr j
    rw [←hu', mulVec_mulVec, he, ←mulVec_mulVec, ←mulVec_smul] at hj
    have hi' := congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hw hj) l
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi'
    exact mul_right_cancel₀ hne hi'
  refine ⟨u i, hu'.symm.trans ((congrArg (fun f => W *ᵥ f) hs).trans ?_)⟩
  funext l
  rw [mulVec_single]
  exact mul_comm (W l i) (u i)

end XXZ.Paper93B.Centre
