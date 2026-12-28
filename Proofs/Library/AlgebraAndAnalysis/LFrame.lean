import XXZ.Paper93BHActual
import XXZ.FcRank

/-! Distinct joint eigenvalues give an invertible matrix of eigenvectors.
The last step uses Matrix.linearIndependent_col_iff_isUnit and
Matrix.isUnit_iff_isUnit_det from leanprover-community/mathlib4
(v4.36.0, Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean, Apache-2.0). -/
noncomputable section
namespace XXZ.Paper93B.Centre
open Step33 Step37 Step37.FcWronskian Matrix

theorem line_frame {n : ℕ} {Z : FcWronskian.Index n → FcMat n}
    {x : Word n → FcWronskian.Index n → ℂ} (hi : Function.Injective x)
    (hl : ∀ i, XXZ.Paper93B.H.IsLine Z (x i)) :
    ∃ W : FcMat n, IsUnit W.det ∧ ∀ j, Z j * W = W * Matrix.diagonal (fun i => x i j) := by
  unfold XXZ.Paper93B.H.IsLine at hl
  choose v hv he using hl
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c h i
    -- Apply a matrix which fixes v i and kills the other columns.
    obtain ⟨p,hp⟩ := fc_interpolate ⊤ Z (fun _ => Algebra.mem_top) v x hi he i
    have h' := congrArg (fun u => p.val *ᵥ u) h
    simp only [mulVec_sum, mulVec_smul, hp, mulVec_zero] at h'
    simpa [smul_ite, smul_eq_zero, hv i] using h'
  let W : FcMat n := Matrix.of fun k i => v i k
  refine ⟨W, (isUnit_iff_isUnit_det W).mp (linearIndependent_col_iff_isUnit.mp hli), ?_⟩
  intro j
  ext k i
  rw [Matrix.mul_diagonal]
  exact (congrFun (he i j) k).trans (mul_comm (x i j) (W k i))

end XXZ.Paper93B.Centre
