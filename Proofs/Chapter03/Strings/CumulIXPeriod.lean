import StringsIX.CumulIXTrace
import StringsIX.CumulIXBond
import StringsIX.ThermoPress
import AnnalsGibbs.MedianField

/-! Convert the exact trace comparison into the thermodynamic notation
of the XXZ free energy. The diagonal charge contributes z(N-L/2).
The generator adds b L Δ to the finite log partition function. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Bethe Gibbs Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {W : Q.Weights} {Δ : ℝ}

def K (z Δ : ℝ) (R : ℕ) (b : ℝ) := Bond.exponent b z Δ 0 0 0 true R

def finite (z Δ : ℝ) (R : ℕ) (b : ℝ) : ℂ :=
  (Real.log (Gibbs.partition (K z Δ R b)) : ℂ) / R + (b:ℂ) * Δ

def limit (z Δ : ℝ) (b : ℝ) : ℂ := (Bond.pressure b Δ z : ℂ) + (b:ℂ) * Δ

theorem finite_limit (z Δ b : ℝ) :
    Tendsto (fun R => finite z Δ R b) atTop (𝓝 (limit z Δ b)) := by
  have h := (Bond.pressure_xxz b Δ z 0 0 0 true).ofReal
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast,finite,K,limit] using
    h.add_const ((b:ℂ)*Δ)

theorem charge_eq (z : ℝ) (R : ℕ) :
    diag (field R z) = z • Bond.centeredNumber R := by
  rw [Bond.number_diagonal,diag]
  congr 1
  funext x
  have he : count x = numberDown x := by
    unfold count numberDown
    exact sum_congr rfl fun i _ => by cases x i <;> simp
  simp only [field,charge_count,he]

theorem exponent_eq (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z b : ℝ) (hR : 2 ≤ R) :
    (b:ℂ) • ordinaryJ W + diag (field R z) =
      (((b*(R:ℝ)*Δ:ℝ):ℂ) • (1 : Product.Physical R)) + K z Δ R b := by
  have ht := Bond.exponent_eq 1 0 0 0 b z Δ 0 true one_ne_zero R
  simp only [div_one,neg_smul] at ht
  have hs (A : Product.Physical R) : (b:ℂ) • A = b • A := by
    ext i j
    simp [Complex.real_smul]
  rw [generator_eq hW hw hΔ hR,charge_eq,K,ht,smul_sub,smul_smul,
    hs,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  abel

theorem exp_scalar (u : ℝ) (A : Product.Physical R) :
    NormedSpace.exp ((u:ℂ) • (1 : Product.Physical R) + A) =
      (Real.exp u : ℂ) • NormedSpace.exp A := by
  let : NormedAlgebra ℚ (Product.Physical R) := .restrictScalars ℚ ℂ _
  have hc : Commute ((u:ℂ) • (1 : Product.Physical R)) A :=
    (Commute.one_left A).smul_left _
  rw [Matrix.exp_add_of_commute _ _ hc,← Algebra.algebraMap_eq_smul_one,
    ← NormedSpace.algebraMap_exp_comm,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
    Matrix.one_mul,← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp]

theorem trace_real {A : Product.Physical R} (h : IsSelfAdjoint A) :
    Matrix.trace (NormedSpace.exp A) = (Gibbs.partition A : ℂ) := by
  have ht := (Complex.nonneg_iff.mp h.exp_nonneg.posSemidef.trace_nonneg).2
  exact Complex.ext rfl ht.symm

theorem periodic_partition (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z b : ℝ) (hR : 2 ≤ R) :
    partitionC (ordinaryJ W) (gibbs (field R z)) b =
      ((Real.exp (b*R*Δ) * Gibbs.partition (K z Δ R b) : ℝ) : ℂ) := by
  rw [← physical_partition _ _ (commute_basic W z R)]
  change Matrix.trace (NormedSpace.exp ((b:ℂ) • ordinaryJ W + diag (field R z))) = _
  have hk : IsSelfAdjoint (K z Δ R b) := Bond.exponent_self _ _ _ _ _ _ _ _
  rw [exponent_eq hW hw hΔ z b hR,exp_scalar,Matrix.trace_smul,smul_eq_mul,
    trace_real hk,Complex.ofReal_mul]

theorem normalized_log (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (hR : 2 ≤ R) :
    (fun b : ℝ => log (partitionC (ordinaryJ W) (gibbs (field R z)) b) / R) =
      finite z Δ R := by
  funext b
  have hp : 0 < Gibbs.partition (K z Δ R b) := partition_pos (Bond.exponent_self _ _ _ _ _ _ _ _)
  have hn : (R:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [periodic_partition hW hw hΔ z b hR,← Complex.ofReal_log (by positivity),
    Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp,finite]
  push_cast
  field_simp
  ring

def coefficient (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :=
  Jets.mixed direction univ (fun b => log (leading hW hw z n b)) 0

theorem periodic_exact (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (z : ℝ) (hR : 2 ≤ R) (hn : n < R) :
    iteratedDeriv n (finite z Δ R) 0 = coefficient hW hw z n := by
  have hh := exact_axis hW hw z hn (univ : Finset (Fin n))
  rw [card_univ,Fintype.card_fin] at hh
  rw [← normalized_log hW hw hΔ z hR,iteratedDeriv_div_const,hh,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  rfl

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.finite_limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.charge_eq
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.exponent_eq
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.exp_scalar
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.trace_real
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.periodic_partition
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.normalized_log
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.periodic_exact
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
