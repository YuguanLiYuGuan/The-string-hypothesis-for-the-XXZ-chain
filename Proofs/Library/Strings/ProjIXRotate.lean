import StringsIX.ProjIXHalf
import StringsIX.ProjIXApply
import StringsIX.ProjIXTrace
import Mathlib.Data.List.FinRange

/-! Exact exchange of the two directions for the physical column
with the projection in the auxiliary trace of Prop. 5.6. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)


open Matrix Charge Charge.Grid
def letterM (e : ℂ) (a d : Bool) := c.highest (a,d) e

def index (n : ℕ) := Equiv.prodCongr (Equiv.refl (Fin c.s)) (groups n)

theorem rotated_column (z : ℝ) (p : Param n) :
    Extra.rotated (spinWeight z) (letterM c p.1) (spins (weights c) p.2) =
      (columnM c z p).submatrix (index c n) (index c n) := by
  ext ⟨i,x⟩ ⟨k,y⟩
  rw [Extra.rotated_apply]
  change Extra.closeSite (spinWeight z) (letterM c p.1)
    (direct (entries (spins (weights c) p.2) x y)) i k =
    joint c z p (Pi.single (k,groups n y) 1) (i,groups n x)
  rw [joint,Finset.sum_eq_single k]
  · simp only [singled,Extra.closeSite,Fintype.sum_prod_type,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,letterM,same_weight,↓reduceIte]
    exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by ring
  · intro j _ hj
    simp only [singled,hj,↓reduceIte,mul_zero,Finset.sum_const_zero]
  · simp

theorem rotated_pass (R : ℕ) (e : ℂ) :
    Extra.passage R (letterM c e) c.topHeight = c.highestPass 1 e := by
  ext x y
  simp only [Extra.passage,Matrix.of_apply,highestPass,Returns.product,Returns.run,
    letters,List.ofFn_eq_map,← List.map_reverse,List.map_map,back]
  rfl

def rowsInserted (z : ℝ) (L : ℕ) (p : Param n) :=
  Matrix.trace (Matrix.diagonal (ordinaryWeights L (spinWeight z)) *
    c.highestPass 1 p.1 * direct (fun i => basicRow L (weights c) (p.2 i)))

theorem trace_equation (z : ℝ) (L : ℕ) (p : Param n) :
    inserted c z L p = rowsInserted c z L p := by
  have h := Extra.exchange L (spinWeight z) (letterM c p.1) (spins (weights c) p.2)
    c.topHeight
  have he : Extra.top c.topHeight =
      (projector c n).submatrix (index c n) (index c n) := by
    rw [projector,← rename_diag]
    rfl
  rw [rotated_column,rename_pow,he,Matrix.submatrix_mul_equiv,rename_trace,rotated_pass] at h
  exact h

#print axioms rotated_column
#print axioms rotated_pass
#print axioms trace_equation
end XXZ.StringsIX.Highest
end
