import StringsIX.SpinImpColumn
import StringsIX.SpinImpEnergy

/-! The two finite trace quotients agree at all displacements.
Cancelling the common ordinary normalization leaves exactly
the inverse n-th power of the additional-site determinant. -/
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

def extraRow (R d : ℕ) (W : Q.Weights) (y b : ℂ) : Square (Basis R d) ℂ :=
  Matrix.of (transfer W y (displacement W b))

def basicRow (R : ℕ) (W : Q.Weights) (b : ℂ) : Square (Spins R) ℂ :=
  plain R (sectionK W (displacement W b))

def rows {I : Type} [Fintype I] [DecidableEq I] (z : I → ℂ) (P : ℂ → Square I ℂ)
    (b : Variables n) := weighted z (fun i => P (b i))

def extraPartition (R : ℕ) (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (b : Variables n) :=
  rows (allWeights R (columnWeight z m) (spinWeight z)) (extraRow R (m+1) W y) b

def basicPartition (R : ℕ) (W : Q.Weights) (z : ℝ) (b : Variables n) :=
  rows (ordinaryWeights R (spinWeight z)) (basicRow R W) b

theorem row_extra (R : ℕ) (W : Q.Weights) (m : ℕ) (y : ℂ) (b : Variables n) (i : Fin n) :
    extraRow R (m+1) W y (b i) = horizontal R (packet W m y b i) (spins W b i) := by
  ext x u
  rw [extraRow,Matrix.of_apply,transfer_eq]
  rfl

theorem extra_exchange (R : ℕ) (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (b : Variables n) :
    extraPartition R W z m y b =
      (gFactor W (m+1) y)⁻¹ ^ n * ((gFactor W 2 0)⁻¹ ^ n) ^ R *
      Matrix.trace (columnMatrix W z 1 0 b ^ R * columnMatrix W z m y b) := by
  rw [extraPartition,rows,funext (row_extra R W m y b),exchange,vertical_packet,
    vertical_spin,smul_pow,rename_pow,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.submatrix_mul_equiv,Matrix.trace_smul,smul_eq_mul,rename_trace,Matrix.trace_mul_comm]

theorem basic_exchange (R : ℕ) (W : Q.Weights) (z : ℝ) (b : Variables n) :
    basicPartition R W z b =
      ((gFactor W 2 0)⁻¹ ^ n) ^ R * Matrix.trace (columnMatrix W z 1 0 b ^ R) := by
  change weighted _ (fun i => plain R (spins W b i)) = _
  rw [exchange_plain,vertical_spin,smul_pow,rename_pow,Matrix.trace_smul,
    smul_eq_mul,rename_trace]

theorem trace_ratio (R : ℕ) (W : Q.Weights) (hw : W.s W.η ≠ 0)
    (z : ℝ) (m : ℕ) (y : ℂ) (b : Variables n) :
    extraPartition R W z m y b / basicPartition R W z b =
      relative W z m y R b / (gFactor W (m+1) y)^n := by
  have h : ((gFactor W 2 0)⁻¹ ^ n) ^ R ≠ 0 := by
    rw [factor_two]
    exact pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hw))))
  rw [extra_exchange,basic_exchange,mul_assoc,mul_div_assoc,
    mul_div_mul_left _ _ h,relative,inv_pow,div_eq_mul_inv _ ((gFactor W (m+1) y)^n),mul_comm]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.row_extra
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.extra_exchange
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.basic_exchange
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.trace_ratio
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
