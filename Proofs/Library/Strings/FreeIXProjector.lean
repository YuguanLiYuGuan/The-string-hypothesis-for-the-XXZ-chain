import StringsIX.FreeIXCap
import StringsIX.FreeIXExchange
import StringsIX.ProjIXRecorded

/-! Transfer of the free-chain closing matrix to the column.
Its value on the reference eigenvector is the identity. -/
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
namespace OpenEnd
variable {c} {z : ℝ} {L : ℕ}


def cutM (c : Resonance.Model) (n : ℕ) :=
  (Extra.cut c.topHeight (n:=n) (Cut.cap (weights c))).submatrix
    (index c n).symm (index c n).symm

theorem move (c : Resonance.Model) (n : ℕ) :
    (cutM c n).submatrix (index c n) (index c n) =
       Extra.cut c.topHeight (n:=n) (Cut.cap (weights c)) := by
  ext i j
  simp [cutM]

theorem amp (c : Resonance.Model) (x : Fin n → Charge.Pair) :
    ∑ y : Fin n → Charge.Pair, tensor (fun _ => Cut.cap (weights c)) x y *
      amplitude (groups n y) = amplitude (groups n x) := by
  let A := Cut.cap (weights c)
  change ∑ y : Fin n → Charge.Pair, (∏ i, A (x i) (y i)) * (∏ i, sing (y i)) = ∏ i, sing (x i)
  simp only [←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : Fin n) (u : Charge.Pair) => A (x i) u * sing u)]
  exact prod_congr rfl fun i _ => congrFun (Cut.cap_fixes (shift_physical c) (shift_nonzero c)) (x i)

theorem keeps (c : Resonance.Model) (n : ℕ) : cutM c n *ᵥ ref c n = ref c n := by
  funext j
  obtain ⟨⟨i,x⟩,rfl⟩ := (index c n).surjective j
  rw [Matrix.mulVec,dotProduct,←Equiv.sum_comp (index c n),Fintype.sum_prod_type]
  have h (k : Fin c.s) (y : Fin n → Charge.Pair) :
      cutM c n (index c n (i,x)) (index c n (k,y)) =
        (Matrix.single c.topHeight c.topHeight (1:ℂ)) i k *
        tensor (fun _ => Cut.cap (weights c)) x y := by
    exact congrArg (fun M : Square (Fin c.s × (Fin n → Charge.Pair)) ℂ => M (i,x) (k,y)) (move c n)
  simp only [h]
  by_cases hi : i = c.topHeight
  · subst i
    rw [Finset.sum_eq_single c.topHeight]
    · simpa [ref,index,Matrix.single_apply] using amp c x
    · intro j _ hj
      simp [Matrix.single_apply, Ne.symm hj]
    · simp
  simp [ref,index,hi,Matrix.single_apply,Ne.symm hi]

#print axioms move
#print axioms amp
#print axioms keeps
end OpenEnd
end XXZ.StringsIX.Highest
end
