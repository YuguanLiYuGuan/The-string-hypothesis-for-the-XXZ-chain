import AnnalsGibbs.ProductLocal
import Mathlib.Data.Matrix.Basis

/-! Section 3, Lemma 3.1. The auxiliary input is the matrix unit Eᵢⱼ.
The normalization and site permutation agree with Product.entry_quotient.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset
open scoped Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass

def U (M : ℕ) (η v : ℂ) {n : ℕ} (p : Equiv.Perm (Fin n)) (i j a b : Fin (M+2)) :
    Physical n := Matrix.of fun x y =>
  action (M+1) η v (words p x) (words p y) (Matrix.single i j 1) a b

#print axioms U
end XXZ.AnnalsGibbs.Product
end
