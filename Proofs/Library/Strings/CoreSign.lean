import StringsIX.CoreNorm

/-! Both signs can be removed without enlarging either free norm.
For the forward passage one uses the number selection rule. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}


theorem sign_abs (c : Model) (a : Bool) (x : Bits n) : ‖c.bitSign a x‖ = 1 := by
  have h := congrArg norm (c.bitSign_sq a x)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (c.bitSign a x)]

theorem sign_star (c : Model) (a : Bool) (n : ℕ) : (c.diagonalD a n)ᴴ = c.diagonalD a n := by
  ext i j
  rw [Matrix.conjTranspose_apply,diagonalD,diagonal_apply,diagonal_apply]
  by_cases h : i = j
  · subst j
    simp [bitSign,spinSign,phase,apply_ite star]
  simp [h,Ne.symm h]

theorem sign_unit (c : Model) (a : Bool) (n : ℕ) : c.diagonalD a n ∈ unitary (Physical n) := by
  constructor <;> rw [Matrix.star_eq_conjTranspose,c.sign_star,c.diagonalD_sq]

theorem sign_agree (c : Model) (a : Bool) {x y : Bits n}
    (h : Bethe.numberDown x = Bethe.numberDown y) : c.bitSign a x = c.bitSign a y := by
  have ht : c.bitSign true x = c.bitSign true y := by rw [c.signs_down,c.signs_down,h]
  cases a
  · rw [← mul_one (c.bitSign false x),← c.bitSign_sq true x,← mul_assoc,c.signs_both,
      ht,← c.signs_both y,mul_assoc,c.bitSign_sq,mul_one]
  exact ht

theorem sign_perm (c : Model) (a : Bool) (π : Equiv.Perm (Fin n)) (x : Bits n) :
    c.bitSign a (words π x) = c.bitSign a x := c.sign_agree a (down_orient π x)

theorem O_eq_right (c : Model) (r a : Bool) (n : ℕ) :
    orient r (c.O a n) = orient r (c.Eop a n) * c.diagonalD a n := by
  ext i j
  simp only [orient,c.O_matrix,diagonalD,Matrix.submatrix_apply,Matrix.mul_diagonal,c.sign_perm]

theorem O_eq_left (c : Model) (r a : Bool) (n : ℕ) :
    orient r (c.O a n) = c.diagonalD a n * orient r (c.Eop a n) := by
  ext i j
  rw [c.O_eq_right,diagonalD,mul_diagonal,diagonal_mul,mul_comm]
  by_cases e : Bethe.numberDown i = Bethe.numberDown j
  · rw [c.sign_agree a e]
  have hv : orient r (c.Eop a n) i j = 0 := by
    apply c.E_number
    rw [count_letters,count_letters]
    change Bethe.numberDown (words (order r n) i) ≠ Bethe.numberDown (words (order r n) j)
    rwa [down_orient,down_orient]
  rw [hv,mul_zero,mul_zero]

theorem remove_sign (r a : Bool) (h : Control S (orient r (c.Eop a n)) B C) :
    Control S (orient r (c.O a n)) B C := by
  constructor
  · rw [c.O_eq_left,CStarRing.norm_mem_unitary_mul _ (c.sign_unit a n)]
    exact h.op
  · rw [c.O_eq_left,diagonalD,Terminal.freeNorm_diagonal _ _ (c.sign_abs a)]
    exact h.forward
  rw [c.O_eq_right,conjTranspose_mul,c.sign_star,diagonalD,Terminal.freeNorm_diagonal _ _ (c.sign_abs a)]
  exact h.backward

#print axioms sign_unit
#print axioms remove_sign
end XXZ.StringsIX.Resonance.Model
end
