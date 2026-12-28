import XXZ.PhaseThreePrimitiveFamily
import XXZ.PhaseThreeLinkGram
import XXZ.FcComplete
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.SMul

/-! Step 60, values §1. Take all maximal minors in the full word basis.
The same rational scaling of every minor is obtained by rescaling one
basis element by a unit of ℚ[X]. Thus the resulting matrices still form
a basis of the saturated order. -/

noncomputable section
open Polynomial Finset Matrix
namespace XXZ.Step61.Fixed
open Step33 Step37
variable {n : ℕ}

def PrimitiveCoordinates (a : OrderBasis n) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ f g : Word n → Word n, ∃ q : ℤ[X],
    (Matrix.of fun i j => (a j).val (f i) (g i)).det = q.map (Int.castRingHom ℚ) ∧
      q.map (Int.castRingHom (ZMod p)) ≠ 0

private abbrev Rows (n : ℕ) := (Word n → Word n) × (Word n → Word n)

private def coordinate (a : OrderBasis n) (r : Rows n) : ℚ[X] :=
  (Matrix.of fun i j => (a j).val (r.1 i) (r.2 i)).det

private theorem coordinate_nonzero (a : OrderBasis n) : ∃ r, coordinate a r ≠ 0 := by
  let T : order n →ₗ[ℚ[X]] (Word n × Word n → ℚ[X]) :=
    { toFun := fun M p => M.val p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ht : Function.Injective T := by
    intro A B h
    exact Subtype.ext (Matrix.ext fun i j => congrFun h (i,j))
  let Z : Matrix (Word n) (Word n × Word n) ℚ[X] := Matrix.of fun j => T (a j)
  have hi : LinearIndependent ℚ[X] Z.row :=
    a.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr ht)
  obtain ⟨e,he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hi
  refine ⟨(fun i => (e i).1, fun i => (e i).2), ?_⟩
  rw [coordinate, ← Matrix.det_transpose]
  exact he

private theorem scale_coordinate (a : OrderBasis n) (d : ℚ) (hd : d ≠ 0) :
    ∃ b : OrderBasis n, ∀ r, coordinate b r = C d * coordinate a r := by
  have hne : Nonempty (Word n) := Fintype.card_pos_iff.mp (by
    rw [sector_card]
    exact Nat.choose_pos (by omega))
  obtain ⟨k⟩ := hne
  let w := fun j : Word n => if j = k then C d else 1
  have hw (j) : IsUnit (w j) := by
    unfold w
    split
    · exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd)
    · exact isUnit_one
  have hprod : ∏ j, w j = C d := by
    unfold w
    rw [prod_ite_eq', ite_eq_left (mem_univ k)]
  refine ⟨a.isUnitSMul hw, fun r => ?_⟩
  let A := Matrix.of fun i j => (a j).val (r.1 i) (r.2 i)
  have he : coordinate (a.isUnitSMul hw) r = (∏ j, w j) * coordinate a r := by
    refine Eq.trans ?_ (Matrix.det_mul_row w A)
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply, Module.Basis.isUnitSMul_apply]
    rfl
  rw [he,hprod]

theorem exists_primitive_orderBasis (n : ℕ) :
    ∃ a : OrderBasis n, IntegralCoordinates a ∧ PrimitiveCoordinates a := by
  classical
  let a : OrderBasis n := rb_basis n (fullRank_all n)
  obtain ⟨d,hd,Q,hQ,hp⟩ := primitive_family (coordinate a) (coordinate_nonzero a)
  obtain ⟨b,hb⟩ := scale_coordinate a d hd
  refine ⟨b, fun f g => ⟨Q (f,g), (hb (f,g)).trans (hQ (f,g))⟩, ?_⟩
  intro p h
  obtain ⟨r,hr⟩ := hp p h
  exact ⟨r.1,r.2,Q r,(hb r).trans (hQ r),hr⟩

end XXZ.Step61.Fixed
