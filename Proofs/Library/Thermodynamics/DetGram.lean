import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! Step70_det §4.3. Input and output volumes from Gram determinants.
For the output, stack evaluation and the conjugate transpose of the
kernel columns, then take determinants in two ways. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace XXZ.Step70.Volume
variable {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

def columns (A : Matrix I J ℂ) : ℝ := Real.sqrt ‖(Aᴴ*A).det‖
def rows (A : Matrix I J ℂ) : ℝ := Real.sqrt ‖(A*Aᴴ).det‖

omit [DecidableEq I] in
theorem columns_nonneg (A : Matrix I J ℂ) : 0 ≤ columns A := Real.sqrt_nonneg _

omit [DecidableEq J] in
theorem rows_nonneg (A : Matrix I J ℂ) : 0 ≤ rows A := Real.sqrt_nonneg _

omit [DecidableEq I] in
theorem columns_sq (A : Matrix I J ℂ) : columns A^2=‖(Aᴴ*A).det‖ :=
  Real.sq_sqrt (norm_nonneg _)

omit [DecidableEq J] in
theorem rows_sq (A : Matrix I J ℂ) : rows A^2=‖(A*Aᴴ).det‖ :=
  Real.sq_sqrt (norm_nonneg _)

theorem columns_square (A : Matrix I I ℂ) : columns A=‖A.det‖ := by
  apply (sq_eq_sq₀ (columns_nonneg _) (norm_nonneg _)).mp
  rw [columns_sq,det_mul,det_conjTranspose,norm_mul,norm_star,sq]

omit [DecidableEq I] in
theorem columns_mul (A : Matrix I J ℂ) (B : Matrix J J ℂ) :
    columns (A*B)=columns A*‖B.det‖ := by
  apply (sq_eq_sq₀ (columns_nonneg _) (mul_nonneg (columns_nonneg _) (norm_nonneg _))).mp
  rw [columns_sq,mul_pow,columns_sq,conjTranspose_mul,←Matrix.mul_assoc,
    Matrix.mul_assoc Bᴴ,det_mul,det_mul,det_conjTranspose,norm_mul,norm_mul,norm_star]
  ring

omit [DecidableEq J] in
theorem rows_mul (A : Matrix I I ℂ) (B : Matrix I J ℂ) :
    rows (A*B)=‖A.det‖*rows B := by
  apply (sq_eq_sq₀ (rows_nonneg _) (mul_nonneg (norm_nonneg _) (rows_nonneg _))).mp
  rw [rows_sq,mul_pow,rows_sq,conjTranspose_mul,←Matrix.mul_assoc,
    Matrix.mul_assoc A B,det_mul,det_mul,det_conjTranspose,norm_mul,norm_mul,norm_star]
  ring

omit [DecidableEq I] [DecidableEq K] in
theorem direct (A : Matrix I J ℂ) (B : Matrix K L ℂ) :
    columns (fromBlocks A 0 0 B)=columns A*columns B := by
  apply (sq_eq_sq₀ (columns_nonneg _) (mul_nonneg (columns_nonneg _) (columns_nonneg _))).mp
  rw [columns_sq,mul_pow,columns_sq,columns_sq,fromBlocks_conjTranspose,fromBlocks_multiply]
  simp only [conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    det_fromBlocks_zero₁₂,norm_mul]

omit [DecidableEq I] [DecidableEq K] in
theorem eliminate (A : Matrix I J ℂ) (B : Matrix K L ℂ) (C : Matrix L J ℂ) :
    columns (fromBlocks A 0 (B*C) B)=columns A*columns B := by
  have he : fromBlocks A 0 (B*C) B = fromBlocks A 0 0 B *
      fromBlocks (1:Matrix J J ℂ) 0 C (1:Matrix L L ℂ) := by
    simp [fromBlocks_multiply]
  rw [he,columns_mul,direct,det_fromBlocks_zero₁₂,det_one,det_one,one_mul,norm_one,mul_one]

omit [DecidableEq K] in
theorem embedded (B : Matrix I I ℂ) : columns (fromRows B (0:Matrix K I ℂ))=‖B.det‖ := by
  rw [←columns_square]
  unfold columns
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    Matrix.mul_zero,add_zero]

omit [DecidableEq I] [DecidableEq K] in
theorem input (A : Matrix I J ℂ) (B D C : Matrix J J ℂ) :
    let T := fromRows B (0:Matrix K J ℂ)
    columns (fromBlocks (A*D) 0 (T*C) T)=columns A*‖D.det‖*‖B.det‖ := by
  dsimp only
  rw [eliminate,columns_mul,embedded]

omit [DecidableEq I] [DecidableEq K] in
theorem input_any (A : Matrix I J ℂ) (B D L : Matrix J J ℂ) (hb : B.det ≠ 0) :
    columns (fromBlocks (A*D) 0 (fromRows L (0:Matrix K J ℂ))
      (fromRows B (0:Matrix K J ℂ)))=columns A*‖D.det‖*‖B.det‖ := by
  have he : fromRows B (0:Matrix K J ℂ)*(B⁻¹*L) = fromRows L (0:Matrix K J ℂ) := by
    rw [fromRows_mul,Matrix.zero_mul,←Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),Matrix.one_mul]
  rw [←he]
  exact input A B D _

omit [DecidableEq I] in
theorem independent (U : Matrix I J ℂ) {T : Matrix J J ℂ} (ht : T.det=1) :
    ((fromRows U T)ᴴ*fromRows U T).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have hz : ((fromRows U T)ᴴ*fromRows U T) *ᵥ (x-y)=0 := by
    rw [Matrix.mulVec_sub,h,sub_self]
  have hh := (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp hz
  rw [fromRows_mulVec] at hh
  have hb : T *ᵥ (x-y)=0 := funext fun i => congrFun hh (.inr i)
  rw [Matrix.mulVec_sub,sub_eq_zero] at hb
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ht.trans_ne one_ne_zero))) hb

theorem output (A : Matrix I I ℂ) (B U : Matrix I J ℂ)
    (T : Matrix J J ℂ) (ht : T.det=1)
    (h : fromCols A B * fromRows U T=0) :
    rows (fromCols A B) = ‖A.det‖ * columns (fromRows U T) := by
  let L := fromCols A B
  let K := fromRows U T
  let W := fromRows L Kᴴ
  let D := fromCols (fromRows (1:Matrix I I ℂ) (0:Matrix J I ℂ)) K
  have hD : D.det=1 := by
    rw [show D=fromBlocks 1 U 0 T from fromCols_fromRows_eq_fromBlocks _ _ _ _,
      det_fromBlocks_zero₂₁,ht,det_one,one_mul]
  have hh : L*K=0 := h
  have hd : W.det=A.det*(Kᴴ*K).det := by
    have hi : L * fromRows (1:Matrix I I ℂ) (0:Matrix J I ℂ) = A := by
      simp [L,fromCols_mul_fromRows]
    rw [←mul_one W.det,←hD,←det_mul]
    unfold W D
    rw [fromRows_mul_fromCols,hh,hi,det_fromBlocks_zero₁₂]
  have hv : ‖W.det‖^2=‖(L*Lᴴ).det‖*‖(Kᴴ*K).det‖ := by
    have he : ‖W.det‖^2=‖(W*Wᴴ).det‖ := by
      rw [det_mul,det_conjTranspose,norm_mul,norm_star,sq]
    rw [he]
    unfold W
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose L Kᴴ,conjTranspose_conjTranspose,
      fromRows_mul_fromCols,hh,det_fromBlocks_zero₁₂,norm_mul]
  rw [hd,norm_mul,mul_pow,sq ‖(Kᴴ*K).det‖,←mul_assoc] at hv
  apply (sq_eq_sq₀ (rows_nonneg _) (mul_nonneg (norm_nonneg _) (columns_nonneg _))).mp
  rw [rows_sq,mul_pow,columns_sq]
  have hp : ‖(Kᴴ*K).det‖ ≠ 0 := norm_ne_zero_iff.mpr (independent U ht)
  exact mul_right_cancel₀ hp hv.symm

end XXZ.Step70.Volume
