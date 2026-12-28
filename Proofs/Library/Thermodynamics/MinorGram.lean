import XXZ.PhaseFourDetGram
import XXZ.PhaseFourMinorSandwich

/-! Passing to square matrices by adjoining orthonormal complementary
coordinates leaves exactly the desired volume factors. -/
noncomputable section
open Matrix
namespace XXZ.Step70.Volume
variable {N m b : Type} [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b]
  [Fintype N] [DecidableEq N]

theorem cycle (e : N ≃ m) (A : Matrix m N ℂ) (B : Matrix N m ℂ) :
    (A*B).det = (B*A).det := by
  let R := A.submatrix id e.symm
  let S := B.submatrix e.symm id
  have hr : R*S=A*B := by
    ext i j
    exact e.symm.sum_comp (fun k => A i k * B k j)
  have hs : S*R=(B*A).submatrix e.symm e.symm := by
    ext i j
    rfl
  rw [←hr,det_mul_comm,hs,det_submatrix_equiv_self]

theorem installed (e : N ≃ (m ⊕ b))
    (J : Matrix N N ℂ) (U : Matrix N m ℂ) (U' : Matrix N b ℂ)
    (V : Matrix m N ℂ) (V' : Matrix b N ℂ)
    (hu : U'ᴴ*U=0) (hv : V*V'ᴴ=0)
    (ho : U'ᴴ*U'=1) (hp : V'*V'ᴴ=1) :
    ‖(fromRows V V'*J*fromCols U U').det‖ = rows V*‖J.det‖*columns U := by
  let S := fromRows V V'
  let T := fromCols U U'
  have hs : (S*Sᴴ).det = (V*Vᴴ).det := by
    unfold S
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
      hv,hp,det_fromBlocks_zero₁₂,det_one,mul_one]
  have ht : (Tᴴ*T).det = (Uᴴ*U).det := by
    unfold T
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul_fromCols,
      hu,ho,det_fromBlocks_zero₂₁,det_one,mul_one]
  have eq : ((S * J * T)ᴴ * (S * J * T)).det =
      (S*Sᴴ).det * (Jᴴ*J).det * (Tᴴ*T).det := by
    rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,cycle e Tᴴ,
      ←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc Jᴴ Sᴴ S,
      Matrix.mul_assoc (Jᴴ*(Sᴴ*S)*J) T Tᴴ,det_mul,det_mul,det_mul,cycle e S,cycle e.symm T,det_mul (Jᴴ) J]
    ring
  rw [hs,ht] at eq
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (rows_nonneg _)
    (norm_nonneg _)) (columns_nonneg _))).mp
  rw [mul_pow,mul_pow,rows_sq,columns_sq,←columns_square (S*J*T),columns_sq,eq,
    det_mul,det_conjTranspose,norm_mul,norm_mul,norm_mul,norm_star,sq]

end XXZ.Step70.Volume
end

