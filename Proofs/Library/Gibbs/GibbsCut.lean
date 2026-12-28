import AnnalsGibbs.ReorderRegular
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Free ends at a cut. Use the actual decomposition of the spin coordinates
in Product.join in both directions. Matrix order and its stability under
tensor products are from mathlib4 v4.36.0 (Apache 2.0), Analysis/Matrix/Order. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

def pieces (r : Bool) (n d : ℕ) : Bits (n+d) ≃ Bits n × Bits d where
  toFun x := (first r n d x, last r n d x)
  invFun x := (words (order r (n+d))).symm
    (Fin.append (words (order r n) x.1) (words (order r d) x.2))
  left_inv x := by simp only [first, last, Equiv.apply_symm_apply,
    Fin.append_castAdd_natAdd, Equiv.symm_apply_apply]
  right_inv x := by simp [first, last, Fin.append_left, Fin.append_right]

theorem join_mul (r : Bool) (A C : Physical n) (B D : Physical d) :
    join r A B * join r C D = join r (A * C) (B * D) := by
  ext x y
  simp only [join, of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun j i => A (first r n d x) i * C i (first r n d y) *
      (B (last r n d x) j * D j (last r n d y))), ← Fintype.sum_prod_type' (f:=fun i j =>
    A (first r n d x) i * C i (first r n d y) *
    (B (last r n d x) j * D j (last r n d y))), ← (pieces r n d).sum_comp]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [pieces, Equiv.coe_fn_mk]
  ring

theorem join_one (r : Bool) (n d : ℕ) :
    join r (1 : Physical n) (1 : Physical d) = 1 := by
  ext x y
  have eq : x = y ↔ first r n d x = first r n d y ∧ last r n d x = last r n d y :=
    (pieces r n d).injective.eq_iff.symm.trans (by simp [pieces])
  simp [join, Matrix.one_apply, eq, ite_and]
  split_ifs <;> rfl

theorem join_pos (r : Bool) {A : Physical n} {B : Physical d} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ join r A B :=
  (ha.posSemidef.kronecker hb.posSemidef |>.submatrix (pieces r n d)).nonneg

theorem trace_join (r : Bool) (A : Physical n) (B : Physical d) :
    (join r A B).trace = A.trace * B.trace := by
  unfold Matrix.trace
  simp only [diag_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun j i => A i i * B j j), ← Fintype.sum_prod_type' (f:=fun i j => A i i * B j j),
    ← (pieces r n d).sum_comp]
  rfl

theorem weighted_join (r : Bool) (S A : Physical n) (T B : Physical d) :
    weighted (join r S T) (join r A B) = weighted S A * weighted T B := by
  have hz (X : Physical n) : (X * Xᴴ).trace.im = 0 :=
    (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose X).trace_nonneg).2.symm
  simp only [weighted, join_mul, square_trace, join_adjoint, trace_join, Complex.mul_re,
    hz, zero_mul, sub_zero]

theorem trace_mono {X Y : Physical n} (h : X ≤ Y) : X.trace.re ≤ Y.trace.re := by
  have ht := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rwa [trace_sub, Complex.sub_re, sub_nonneg] at ht

theorem trace_pos_mul {X Y : Physical n} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ (X * Y).trace.re := by
  have h := (Complex.nonneg_iff.mp
    (hx.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt Y)).trace_nonneg).1
  rwa [trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
    (CFC.sqrt_nonneg Y).star_eq, CFC.sqrt_mul_sqrt_self _ hy, trace_mul_comm] at h

theorem compare {S T A : Physical n} {C : ℝ}
    (h : S * Sᴴ ≤ (C:ℂ) • (T * Tᴴ)) :
    weighted S A ≤ C * weighted T A := by
  have ht := trace_pos_mul (sub_nonneg.mpr h) (posSemidef_conjTranspose_mul_self A).nonneg
  simp only [Matrix.sub_mul, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at ht
  rwa [weighted_trace, weighted_trace]

theorem cut_of_order {S : Product.State} {C : ℝ}
    (h : ∀ r n d, S (n+d) * (S (n+d))ᴴ ≤
      (C:ℂ) • join r (S n * (S n)ᴴ) (S d * (S d)ᴴ)) : Cut S C := by
  intro r n d A B
  have he := h r n d
  rw [← join_mul, ← join_adjoint] at he
  rw [mul_assoc, ← weighted_join r]
  exact compare he

#print axioms join_mul
#print axioms join_one
#print axioms join_pos
#print axioms trace_join
#print axioms weighted_join
#print axioms trace_mono
#print axioms trace_pos_mul
#print axioms compare
#print axioms cut_of_order
end XXZ.AnnalsGibbs.Gibbs
end
