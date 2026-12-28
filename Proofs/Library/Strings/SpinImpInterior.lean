import StringsIX.SpinImpNorm

/-! Disjoint ordinary bonds commute with the perturbation, including
terms that flip both spins. The proof works in the fixed physical
basis and uses the same reordering as the norm computation. -/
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
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def onSecond (D : Type) [DecidableEq D] (A : Square I ℂ) : Square (D × I) ℂ :=
  Matrix.of fun x u => if x.1=u.1 then A x.2 u.2 else 0

theorem disjoint_factors (V : Square D ℂ) (A : Square I ℂ) :
    Commute (extend I V) (onSecond D A) := by
  show extend I V * onSecond D A = onSecond D A * extend I V
  ext ⟨i,x⟩ ⟨j,u⟩
  simp [Matrix.mul_apply,extend,Matrix.blockDiagonal_apply,onSecond,Fintype.sum_prod_type,
    mul_ite,mul_comm]

def onInterior (d : ℕ) (A : Square (Spins R) ℂ) : Square (Basis (R+2) d) ℂ :=
  (onSecond (Edge d) A).submatrix (splitSites R d) (splitSites R d)

theorem interior_commutes (W : Q.Weights) (d : ℕ) (y : ℂ) (A : Square (Spins R) ℂ) :
    Commute (localV W R d y) (onInterior d A) := by
  show localV W R d y * onInterior d A = onInterior d A * localV W R d y
  rw [as_blocks,onInterior,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    (disjoint_factors _ _).eq]

def innerSite (i : Fin R) : Fin (R+2) := i.succ.castSucc

theorem last_ne_inner (i : Fin R) : Fin.last (R+1) ≠ innerSite i := by
  intro h
  have e := congrArg Fin.val h
  simp [innerSite] at e
  omega

theorem zero_ne_inner (i : Fin R) : (0:Fin (R+2)) ≠ innerSite i := by
  intro h
  have e := congrArg Fin.val h
  simp [innerSite] at e

theorem outside_split (x u : Basis (R+2) d) (i j : Fin R) :
    outside x.1 u.1 (innerSite i) (innerSite j) =
    if x.1 (Fin.last (R+1))=u.1 (Fin.last (R+1)) ∧ x.1 0=u.1 0 then
      outside (segment x) (segment u) i j else 0 := by
  have h : (∀ k, k ≠ innerSite i → k ≠ innerSite j → x.1 k=u.1 k) ↔
      (x.1 (Fin.last (R+1))=u.1 (Fin.last (R+1)) ∧ x.1 0=u.1 0) ∧
      ∀ k, k ≠ i → k ≠ j → segment x k=segment u k := by
    constructor
    · intro he
      exact ⟨⟨he _ (last_ne_inner i) (last_ne_inner j),he _ (zero_ne_inner i) (zero_ne_inner j)⟩,
        fun k hi hj => he (innerSite k) (by simpa [innerSite] using hi) (by simpa [innerSite] using hj)⟩
    rintro ⟨⟨hl,hz⟩,he⟩ k
    refine Fin.lastCases (fun _ _ => hl) (fun l => ?_) k
    refine Fin.cases (fun _ _ => hz) (fun a => ?_) l
    intro hi hj
    exact he a (fun e => hi (congrArg innerSite e)) (fun e => hj (congrArg innerSite e))
  simp only [outside,h,ite_and]

def bondOp (W : Q.Weights) (i j : Fin R) : Square (Spins R) ℂ :=
  Matrix.of fun x u => entryBond W x u i j

theorem inside_bond (W : Q.Weights) (d : ℕ) (i j : Fin R) :
    extend (Fin d) (bondOp W (innerSite i) (innerSite j)) =
      onInterior d (bondOp W i j) := by
  ext x u
  rw [extend,Matrix.blockDiagonal_apply,onInterior,Matrix.submatrix_apply,onSecond,Matrix.of_apply]
  change _ = if ends (Fin.last (R+1)) 0 x = ends (Fin.last (R+1)) 0 u then
    bondOp W i j (segment x) (segment u) else 0
  simp only [bondOp,Matrix.of_apply,entryBond,outside_split x u,ends,Prod.mk.injEq]
  by_cases h : x.2=u.2 <;> by_cases h₀ : x.1 0=u.1 0 <;>
    by_cases h₁ : x.1 (Fin.last (R+1))=u.1 (Fin.last (R+1)) <;>
    simp [h,h₀,h₁,segment,innerSite]

theorem bond_commutes (W : Q.Weights) (d : ℕ) (y : ℂ) (i j : Fin R) :
    Commute (localV W R d y) (extend (Fin d) (bondOp W (innerSite i) (innerSite j))) := by
  rw [inside_bond]
  exact interior_commutes _ _ _ _

theorem difference_commutes (hW : Physical W) (hw : W.s W.η ≠ 0) {y : ℂ}
    (hy : Good W d y) (i j : Fin R) :
    Commute (J W y - extend (Fin d) (ordinaryJ W))
      (extend (Fin d) (bondOp W (innerSite i) (innerSite j))) := by
  rw [difference hW hw hy R]
  exact bond_commutes _ _ _ _ _

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.disjoint_factors
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.interior_commutes
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.outside_split
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.inside_bond
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.bond_commutes
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.difference_commutes
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
