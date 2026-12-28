import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Step 70, determinant comparison in §4.2. A correction supported on
a few directions costs only those directions, even for a singular top
left submatrix. The ring identity needs no singular values. -/
noncomputable section
open Matrix
namespace XXZ.Step70.Volume
variable {m b r : Type} [Fintype m] [DecidableEq m] [Fintype b] [DecidableEq b]
  [Fintype r] [DecidableEq r] {𝕜 : Type} [Field 𝕜]

theorem correction (A : Matrix m m 𝕜) (B : Matrix m b 𝕜) (C : Matrix b m 𝕜)
    (D : Matrix b b 𝕜) (W : Matrix m r 𝕜) (Z : Matrix r m 𝕜)
    (H : Matrix m m 𝕜) (K : Matrix m b 𝕜) (L : Matrix b m 𝕜) (M : Matrix b b 𝕜)
    (hi : fromBlocks A B C D * fromBlocks H K L M = 1) :
    (A - W * Z).det = (fromBlocks A B C D).det *
      (fromBlocks (1 - Z * H * W) (-(Z*K)) (L*W) M).det := by
  let X := fromBlocks A B C D
  let Y := fromBlocks H K L M
  let S : Matrix (m ⊕ b) (r ⊕ b) 𝕜 := fromBlocks W 0 0 1
  let T : Matrix (r ⊕ b) (m ⊕ b) 𝕜 := fromBlocks (-Z) 0 (-C) (1-D)
  have il : C*H + D*L = 0 := by
    rw [←fromBlocks_one] at hi
    rw [fromBlocks_multiply] at hi
    exact congrArg toBlocks₂₁ hi
  have ir : C*K + D*M = 1 := by
    rw [←fromBlocks_one] at hi
    rw [fromBlocks_multiply] at hi
    exact congrArg toBlocks₂₂ hi
  have hx : IsUnit X.det := by
    have hh : X.det * Y.det = 1 := by rw [←det_mul, show X*Y=1 from hi, det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (by rw [hh]; exact one_ne_zero))
  have eq : X + S*T = fromBlocks (A - W*Z) B 0 1 := by
    simp [X,S,T,fromBlocks_multiply,fromBlocks_add,sub_eq_add_neg]
  have ty : T*Y = fromBlocks (-(Z*H)) (-(Z*K)) L (M-1) := by
    have e₁ : -C*H + (1-D)*L = L := by
      rw [Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, ←sub_eq_zero]
      rw [show - (C*H)+(L-D*L)-L = -(C*H+D*L) by abel, il, neg_zero]
    have e₂ : -C*K + (1-D)*M = M-1 := by
      rw [Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul]
      calc
        _ = M - (C*K+D*M) := by abel
        _ = _ := by rw [ir]
    dsimp only [T,Y]
    rw [fromBlocks_multiply,e₁,e₂]
    simp
  have ot : 1 + T*Y*S = fromBlocks (1 - Z*H*W) (-(Z*K)) (L*W) M := by
    rw [ty,fromBlocks_multiply,←fromBlocks_one]
    rw [fromBlocks_add]
    simp [sub_eq_add_neg, add_comm,add_left_comm]
  have hxy : X⁻¹ = Y := Matrix.inv_eq_right_inv hi
  have := Matrix.det_add_mul S T hx
  rw [eq, det_fromBlocks_zero₂₁, det_one, mul_one, hxy, ot] at this
  exact this

end XXZ.Step70.Volume
end

