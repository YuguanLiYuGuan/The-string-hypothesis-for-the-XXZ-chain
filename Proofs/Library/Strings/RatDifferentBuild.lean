import StringsIX.RatDifferentFinite
import StringsIX.RatDifferentVariables

/-! The coefficient identities at every subset of the thermal shifts
give a recurrence in one commutative ring. No ring operations on
the series need to be postulated. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Taylor
namespace Transfer
attribute [local instance] Mixed.ring
variable {W : Q.Weights} {n : ℕ}
variable (A : Transfer W n) (E : Mixed (univ : Finset (Fin n)))

def elem (z : ℂ) (i j : ℤ) := E.pack (A.F z i j)

theorem read_elem (z : ℂ) (i j : ℤ) : E.read (A.elem E z i j) = A.F z i j :=
  E.read_pack _

theorem read_product (z : ℂ) (i j k l : ℤ) (S : Finset (Fin n)) :
    E.read (A.elem E z i j * A.elem E z k l) S =
      ∑ U ∈ S.powerset, A.F z i j U * A.F z k l (S \ U) := by
  rw [E.mul _ _ S (subset_univ _),A.read_elem,A.read_elem]
  rfl

theorem recurrence (z : ℂ) : ThreeTerm (A.elem E z) where
  diagonal := by
    intro i
    apply E.read_bijective.injective
    rw [A.read_elem,A.diagonal,map_zero]
  step := by
    intro i k hik
    apply E.read_bijective.injective
    funext S
    rw [map_add,Pi.add_apply,A.read_product,A.read_product,A.read_product]
    exact A.step z i k hik S

def build : Column W n where
  R := E.R
  read := E.read
  extract := fun x y => E.mul x y _ (subset_univ _)
  invertible := E.unit
  F := A.elem E
  recursion := A.recurrence E
  regular := by
    intro i j _ S
    simp only [A.read_elem]
    exact A.regular i j S
  adjacent := by
    intro i z
    rw [A.read_elem,A.adjacent]

def column : Column W n := A.build (Mixed.full n)

theorem column_eq (i j : ℤ) (z : ℂ) : A.column.Q i j z = A.F z i j :=
  A.read_elem _ z i j

end Transfer

#print axioms XXZ.AnnalsGibbs.Distinct.Transfer.read_product
#print axioms XXZ.AnnalsGibbs.Distinct.Transfer.recurrence
#print axioms XXZ.AnnalsGibbs.Distinct.Transfer.build
#print axioms XXZ.AnnalsGibbs.Distinct.Transfer.column_eq
end XXZ.AnnalsGibbs.Distinct
end
