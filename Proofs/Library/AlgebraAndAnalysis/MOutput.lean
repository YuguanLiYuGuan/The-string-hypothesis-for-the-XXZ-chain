import XXZ.Paper93BBasics

/-! 93B, 03_complete_strings.tex, the output variation after eq:rescale.
In ascending monomial order the columns for A precede those for V₁.
The constant polynomial 1 therefore occurs on the left in the padded
resultant. We use Polynomial.resultant_one_left and Matrix.det_fromBlocks_zero₁₂
from leanprover-community/mathlib4 v4.36.0 (Apache-2.0). -/
noncomputable section
open Polynomial Matrix
namespace XXZ.Paper93B.String
open Step37.FcWronskian Step60.Fusion Step61.Chart Step65.Det.Isotropic
variable {n m b s k : ℕ} {L P S A V W : ℂ[X]}

theorem output_first_det (m : ℕ) (hL : L.Monic) (hb : L.natDegree = b) :
    (columns (m+b) m L 1).det = (-1:ℂ)^(m*b) := by
  have hc := hL.coeff_natDegree
  rw [hb] at hc
  rw [columns_det (b:=m) (n:=b) L 1 hb.le (by simp), resultant_one_left,
    hc, one_pow, mul_one]

theorem output_block_det (hL : L.Monic) (hb : L.natDegree = b)
    (D : Matrix (Fin n) (Fin (m+b)) ℂ) :
    (Matrix.fromBlocks (columns (m+b) m L 1) 0 D 1).det = (-1:ℂ)^(m*b) := by
  rw [det_fromBlocks_zero₁₂, det_one, mul_one, output_first_det m hL hb]

/-- Input coordinates are the coefficients of A, V₁ and W₁, in that order.
The output coordinates are those of the variations of Q and U. -/
def outputMat (n m s p : ℕ) (P S : ℂ[X]) : Matrix (Index n) (Index n) ℂ :=
  Matrix.fromBlocks (columns n m (P.comp (orbitLambda s p)) 1) 0
    (columns n m (C (-((-1:ℂ)^p))*S.comp (orbitLambda s p)) 0) 1

theorem outputMat_action (s p : ℕ) (h : m ≤ n) (hA : A.degree < m)
    (hV : V.degree < n-m) :
    outputMat n m s p P S *ᵥ Sum.elim (glue n m A V) (fun i : Fin n => W.coeff i.val) =
      pack n (P.comp (orbitLambda s p)*A+V)
        (C (-((-1:ℂ)^p))*S.comp (orbitLambda s p)*A+W) := by
  rw [outputMat, fromBlocks_mulVec, zero_mulVec, add_zero, one_mulVec]
  funext i
  cases i with
  | inl i =>
    change (columns n m _ 1 *ᵥ glue n m A V) i = (P.comp (orbitLambda s p)*A+V).coeff i.val
    rw [columns_apply h _ _ hA hV, one_mul]
  | inr i =>
    change (columns n m _ 0 *ᵥ glue n m A V) i + W.coeff i.val =
      (C (-((-1:ℂ)^p))*S.comp (orbitLambda s p)*A+W).coeff i.val
    rw [columns_apply h _ _ hA hV, zero_mul, add_zero, coeff_add]

theorem outputMat_det (hs : 0 < s) (p : ℕ) (hn : n = m + k*s)
    (hP : P.Monic) (hp : P.natDegree = k) :
    (outputMat n m s p P S).det = (-1:ℂ)^(m*(k*s)) := by
  subst n
  have hL := hP.comp (lambda_monic hs p) (lambda_pos hs p).ne'
  have hb : (P.comp (orbitLambda s p)).natDegree = k*s := by
    rw [natDegree_comp, hp, lambda_deg]
  unfold outputMat
  exact output_block_det hL hb _

end XXZ.Paper93B.String
