import AnnalsGibbs.NormQuot

/-! Recover one physical quotient entry from a representative of its
input column. Both changes of coordinates only involve the auxiliary
dimension. The two scalar sums follow from Mathlib's matrix_eq_sum_single
and mulVec_single_one (mathlib4 v4.36.0, Apache 2.0).
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset
open scoped Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 900000

open scoped Matrix.Norms.L2Operator

variable {M n : ℕ} {η v : ℂ}

theorem expand_units (A : EndSpace M) :
    A = ∑ i, ∑ j, A i j • (Matrix.single i j 1 : EndSpace M) := by
  simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single A

theorem quotient_coordinate (A : EndSpace (M+1)) (η : ℂ) (k : Index M) :
    quotientMap (M+1) η A k = ∑ i, ∑ j,
      A i j * quotientMap (M+1) η (Matrix.single i j 1) k := by
  conv_lhs => rw [expand_units A]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem action_units (A : EndSpace (M+1)) (η v : ℂ) (p : Equiv.Perm (Fin n))
    (x y : Bits n) :
    action (M+1) η v (words p x) (words p y) A =
      ∑ i, ∑ j, A i j • action (M+1) η v (words p x) (words p y) (Matrix.single i j 1) := by
  conv_lhs => rw [expand_units A]
  simp only [action,map_sum,map_smul,Finset.smul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem entry_from_U (hp : Regular (M+1) η) (hs : S η v (M+1) ≠ 0)
    (p : Equiv.Perm (Fin n)) (k l : Index M) (A : EndSpace (M+1))
    (hA : quotientMap (M+1) η A = Pi.single l 1) :
    entry M η v p k l =
      ∑ i, ∑ j, ∑ a, ∑ b, (A i j * quotientMap (M+1) η (Matrix.single a b 1) k) •
        U M η v p i j a b := by
  ext x y
  have e := entry_quotient hp hs p x y A
  rw [hA,Matrix.mulVec_single_one,action_units A] at e
  change entry M η v p k l x y = _
  refine (congrFun e k).trans ?_
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Matrix.smul_apply,U,Matrix.of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [quotient_coordinate]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

#print axioms expand_units
#print axioms quotient_coordinate
#print axioms action_units
#print axioms entry_from_U
end XXZ.AnnalsGibbs.Product
end
