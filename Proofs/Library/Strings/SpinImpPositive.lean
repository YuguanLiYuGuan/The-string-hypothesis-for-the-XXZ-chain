import StringsIX.SpinImpField
import AnnalsGibbs.GibbsWeight

/-! The ordinary partition function has positive real part on the
whole real axis. The argument uses self-adjointness of the ordinary XXZ generator. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
open scoped ComplexConjugate

theorem real_delta (W : Q.Weights) : conj (W.c W.η) = W.c W.η := by
  obtain ⟨he,_,hc,_,hp⟩ := W.symm
  rw [←hc,he,hp]

theorem bond_symmetric (W : Q.Weights) (hw : W.s W.η ≠ 0) (x u : Spins R) (i p : Fin R) :
    conj (entryBond W u x i p) = entryBond W x u i p := by
  have he : conj (outside u x i p) = outside x u i p := by
    simp [outside,eq_comm]
  have h (j k r s : Bool) : conj (xxz (W.c W.η) k j s r) = xxz (W.c W.η) j k r s := by
    cases j <;> cases k <;> cases r <;> cases s <;> simp [xxz,real_delta W]
  rw [entryBond,entryBond,raw,raw,local_bond W hw,local_bond W hw,map_mul,he,h]

theorem walk_symmetric (W : Q.Weights) (hw : W.s W.η ≠ 0) (x u : Spins R)
    (i : Fin R) (l : List (Fin R)) :
    conj (walk (entryBond W u x) i l) = walk (entryBond W x u) i l := by
  induction l generalizing i with
  | nil => simp [walk]
  | cons p l ih => rw [walk_cons,walk_cons,map_add,bond_symmetric W hw,ih]

theorem ordinary_self (hW : Physical W) (hw : W.s W.η ≠ 0) (R : ℕ) :
    IsSelfAdjoint (ordinaryJ (R:=R+2) W) := by
  show star _ = _
  ext x u
  change conj (ordinaryJ W u x) = ordinaryJ W x u
  rw [cycle_insertions hW hw u x _ _ _ (split_chain R),
    cycle_insertions hW hw x u _ _ _ (split_chain R),walk_symmetric W hw]

theorem exponent_self (hW : Physical W) (hw : W.s W.η ≠ 0) (R : ℕ) (z b : ℝ) :
    IsSelfAdjoint ((b:ℂ) • ordinaryJ W + diag (field (R+2) z)) := by
  have hs : IsSelfAdjoint (diag (field (R+2) z)) := by
    show star _ = _
    ext x u
    change conj (diag (field (R+2) z) u x) = _
    by_cases h : x=u <;> simp [diag,h,eq_comm]
  have hb : IsSelfAdjoint (b:ℂ) := by simp [IsSelfAdjoint]
  exact (hb.smul (ordinary_self hW hw R)).add hs

theorem denominator_pos (hW : Physical W) (hw : W.s W.η ≠ 0) (R : ℕ) (z b : ℝ) :
    0 < (Chain.partition (ordinaryJ W) (field (R+2) z) b).re :=
  Gibbs.partition_pos (exponent_self hW hw R z b)

theorem denominator_ne (hW : Physical W) (hw : W.s W.η ≠ 0) (R : ℕ) (z b : ℝ) :
    Chain.partition (ordinaryJ W) (field (R+2) z) b ≠ 0 := by
  intro h
  have e := denominator_pos hW hw R z b
  rw [h,zero_re] at e
  exact lt_irrefl _ e

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.real_delta
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.bond_symmetric
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.ordinary_self
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.exponent_self
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.denominator_pos
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.denominator_ne
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
