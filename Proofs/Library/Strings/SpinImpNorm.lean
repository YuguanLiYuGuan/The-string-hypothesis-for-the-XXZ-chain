import StringsIX.SpinImpExpectation
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The norm of the perturbation is independent of chain length.
Group the two ordinary endpoints with the additional spin. The
operator becomes a direct sum of copies of the same local matrix. -/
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
open scoped Matrix.Norms.L2Operator
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def copies (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] :
    NonUnitalStarAlgHom ℂ (Square I ℂ) (Square (I × D) ℂ) where
  toFun := extend D
  map_zero' := by
    ext x u
    simp [extend,Matrix.blockDiagonal_apply]
  map_add' := by
    intro A B
    ext x u
    by_cases h : x.2=u.2 <;> simp [extend,Matrix.blockDiagonal_apply,h]
  map_mul' := fun A B => (extend_mul A B).symm
  map_smul' := by
    intro c A
    ext x u
    by_cases h : x.2=u.2 <;> simp [extend,Matrix.blockDiagonal_apply,h]
  map_star' := by
    intro A
    ext x u
    by_cases h : x.2=u.2 <;> simp [extend,Matrix.blockDiagonal_apply,h,eq_comm]

theorem norm_extend [Nonempty D] (A : Square I ℂ) : ‖extend D A‖ = ‖A‖ := by
  apply NonUnitalStarAlgHom.norm_map (copies I D) _ A
  intro P Q h
  obtain ⟨k⟩ := ‹Nonempty D›
  ext i j
  have e := congrArg (fun T : Square (I × D) ℂ => T (i,k) (j,k)) h
  change extend D P (i,k) (j,k) = extend D Q (i,k) (j,k) at e
  simpa [extend] using e

theorem norm_rename (e : D ≃ I) (A : Square I ℂ) :
    ‖A.submatrix e e‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (Matrix.reindexStarAlgEquiv ℂ ℂ e.symm)
    (Matrix.reindexStarAlgEquiv ℂ ℂ e.symm).injective A

def segment (x : Basis (R+2) d) : Spins R := fun i => x.1 i.succ.castSucc

def decompose (x : Basis (R+2) d) : Edge d × Spins R :=
  (ends (Fin.last (R+1)) 0 x,segment x)

theorem decomposition (R d : ℕ) :
    Function.Bijective (decompose : Basis (R+2) d → Edge d × Spins R) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x u h
    have e : ends (Fin.last (R+1)) 0 x = ends (Fin.last (R+1)) 0 u := congrArg Prod.fst h
    have f : segment x = segment u := congrArg Prod.snd h
    simp only [ends,Prod.mk.injEq] at e
    refine Prod.ext ?_ e.2.1
    funext j
    refine Fin.lastCases e.1 (fun i => ?_) j
    refine Fin.cases e.2.2 (fun k => ?_) i
    exact congrFun f k
  simp [Basis,Edge,Spins,pow_add]
  ring

def splitSites (R d : ℕ) : Basis (R+2) d ≃ Edge d × Spins R :=
  Equiv.ofBijective decompose (decomposition R d)

theorem agree_iff (x u : Basis (R+2) d) :
    (∀ i ∈ interior R, x.1 i=u.1 i) ↔ segment x=segment u := by
  simp [interior,segment,funext_iff]

theorem as_blocks (W : Q.Weights) (R d : ℕ) (y : ℂ) :
    localV W R d y = (extend (Spins R) (perturbation W y)).submatrix
      (splitSites R d) (splitSites R d) := by
  ext x u
  rw [localV,Matrix.of_apply,Matrix.submatrix_apply,extend,Matrix.blockDiagonal_apply]
  change _ = if segment x=segment u then
    perturbation W y (ends (Fin.last (R+1)) 0 x) (ends (Fin.last (R+1)) 0 u) else 0
  by_cases h : segment x=segment u <;> simp [agree_iff,h]

theorem local_norm (W : Q.Weights) (R d : ℕ) (y : ℂ) :
    ‖localV W R d y‖ = ‖perturbation (d:=d) W y‖ := by
  rw [as_blocks,norm_rename,norm_extend]

theorem norm_difference (hW : Physical W) (hw : W.s W.η ≠ 0) {y : ℂ}
    (hy : Good W d y) (R : ℕ) :
    ‖J (R:=R+2) W y - extend (Fin d) (ordinaryJ W)‖ = ‖perturbation (d:=d) W y‖ := by
  rw [difference hW hw hy,local_norm]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.norm_extend
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.norm_rename
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.decomposition
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.agree_iff
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.as_blocks
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.local_norm
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.norm_difference
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
