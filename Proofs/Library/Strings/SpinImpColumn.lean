import StringsIX.SpinImpSlot
import StringsIX.SpinImpExchange
import StringsIX.ImpLimit

/-! The actual column transfer matrix, with the basis grouped
into pairs, is the vertical contraction. The factor contributed
by each thermal pair is exactly g_d(y). -/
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
variable {y : ℂ}

def groups (n : ℕ) : (Fin n → Pair) ≃ Singlet.State n where
  toFun x i := x i.1 i.2
  invFun x := atPair x
  left_inv _ := rfl
  right_inv _ := rfl

def displacement (W : Q.Weights) (b : ℂ) := 2 * W.s W.η * b

theorem shifted_pair (W : Q.Weights) (m : ℕ) (y : ℂ) (b : Variables n) (i : Fin n) :
    (fun j => shifted W (shift W b) m y (i,j)) =
      let v := (-y-(m+1:ℕ)*W.η)/2
      fun j : Bool => if j then v-displacement W (b i)/4 else v+W.η+displacement W (b i)/4 := by
  funext j
  cases j <;> simp [shifted,shift,displacement] <;> ring

def packet (W : Q.Weights) (m : ℕ) (y : ℂ) (b : Variables n) (i : Fin n) :
    Gate (Fin (m+1)) Pair ℂ := sectionB W y (displacement W (b i))

def entries {I : Type} (P : Fin n → Gate I Pair ℂ) (x u : Fin n → Pair)
    (i : Fin n) : Square I ℂ :=
  Matrix.of fun j k => P i j k (x i) (u i)

theorem bare_packet (W : Q.Weights) (m : ℕ) (y : ℂ) (b : Variables n)
    (x u : Fin n → Pair) (i : Fin n) :
    entries (packet W m y b) x u i =
      (gFactor W (m+1) y)⁻¹ •
        bare W m (shifted W (shift W b) m y) (groups n x) (groups n u) i := by
  ext j k
  rw [entries,Matrix.of_apply,packet,sectionB,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,bare,Matrix.of_apply,shifted_pair,B,div_eq_mul_inv,mul_comm]
  rfl

theorem vertical_packet (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (b : Variables n) :
    vertical (columnWeight z m) (packet W m y b) =
      (gFactor W (m+1) y)⁻¹ ^ n •
        (columnMatrix W z m y b).submatrix (groups n) (groups n) := by
  ext x u
  rw [vertical_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply]
  change weighted (columnWeight z m) (entries (packet W m y b) x u) =
    _ * column W z (shift W b) (pairs n) m y (Pi.single (groups n u) 1) (groups n x)
  rw [funext (bare_packet W m y b x u),weighted_scale,column,column_factor]

def spinWeight (z : ℝ) (b : Bool) := columnWeight z 1 (finTwoEquiv.symm b)

def spins (W : Q.Weights) (b : Variables n) (i : Fin n) : Gate Bool Pair ℂ :=
  sectionK W (displacement W (b i))

theorem spin_entries (W : Q.Weights) (b : Variables n) (x u : Fin n → Pair) (i : Fin n) :
    entries (spins W b) x u i =
      (entries (packet W 1 0 b) x u i).submatrix finTwoEquiv.symm finTwoEquiv.symm := by
  ext j k
  cases j <;> cases k <;> rfl

theorem vertical_spin (W : Q.Weights) (z : ℝ) (b : Variables n) :
    vertical (spinWeight z) (spins W b) =
      (gFactor W 2 0)⁻¹ ^ n •
        (columnMatrix W z 1 0 b).submatrix (groups n) (groups n) := by
  rw [←vertical_packet W z 1 0 b]
  ext x u
  rw [vertical_apply,vertical_apply]
  change weighted (spinWeight z) (entries (spins W b) x u) =
    weighted (columnWeight z 1) (entries (packet W 1 0 b) x u)
  rw [funext (spin_entries W b x u)]
  exact rename_weighted finTwoEquiv.symm (columnWeight z 1) _

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.shifted_pair
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.bare_packet
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.vertical_packet
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.spin_entries
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.vertical_spin
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
