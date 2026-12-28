import StringsIX.ZeroIXPhysical
import AnnalsGibbs.CovBond

/-! thermal/05_column.tex 84–85. Restoring the physical trace, including the
scalar shift for each bond in the finite-difference expansion. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Pressure
open Finset Matrix Metric Filter
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 900000
variable {L : ℕ}

def bonds (b Δ : ℝ) (U : Finset (Fin L)) :=
  ∑ i ∈ U, Gibbs.Bond.pair b Δ 0 L i.val (finRotate L i).val

def raw (z Δ : ℝ) (U : Finset (Fin L)) (b : ℝ) :=
  z • centeredNumber L + bonds b Δ U

theorem product_trace (z : ℝ) (Y : Product.Physical L)
    (hc : Commute (z • centeredNumber L) Y) :
    expected z (NormedSpace.exp Y) =
      Matrix.trace (NormedSpace.exp (z • centeredNumber L + Y)) /
        (spinSum z : ℂ) ^ L := by
  rw [Matrix.exp_add_of_commute _ _ hc, ← charge_eq, Grid.gibbs_diag]
  simp only [expected, law_entry, Matrix.trace, diag_apply, diagonal_mul, Finset.sum_div]
  exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _

theorem scaled_part (b Δ : ℝ) (U : Finset (Fin L)) :
    ((b:ℂ) * scale Δ) • part Δ U =
      (((b * (U.card:ℝ) * Δ:ℝ):ℂ) • (1 : Product.Physical L)) + bonds b Δ U := by
  have hs (x : ℝ) (A : Product.Physical L) : (x:ℂ) • A = x • A := by
    ext i j
    simp [Complex.real_smul]
  rw [← Complex.ofReal_mul, hs, hs, part, Finset.smul_sum]
  have ht (i : Fin L) :
      (b * scale Δ) • unitTerm Δ i =
        (b * Δ) • (1 : Product.Physical L) +
          Gibbs.Bond.pair b Δ 0 L i.val (finRotate L i).val := by
    rw [unitTerm, smul_smul, mul_inv_cancel_right₀ (scale_pos Δ).ne',
      Grid.Cumulant.term, smul_add, smul_smul, Gibbs.Bond.pair, Gibbs.Bond.pair, one_smul]
  simp only [ht, sum_add_distrib, sum_const, bonds]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_left_comm, mul_assoc]

theorem restored (z Δ b : ℝ) (U : Finset (Fin L))
    (h : IsSelfAdjoint (raw z Δ U b)) :
    partition L z Δ ((b:ℂ) * scale Δ) U =
      ((Real.exp (b * U.card * Δ) * Gibbs.partition (raw z Δ U b) /
        (spinSum z)^L : ℝ) : ℂ) := by
  have hc : Commute (z • centeredNumber L) (bonds b Δ U) := by
    rw [centeredNumber, ← totalSz_eq]
    exact (Commute.sum_right _ _ _ fun i _ =>
      totalSz_pair b Δ 0 i.isLt (finRotate L i).isLt).neg_left.smul_left z
  rw [partition, evaluate, scaled_part, product_trace z _
    (((Commute.one_right _).smul_right _).add_right hc), add_left_comm, ← raw,
    exp_scalar, trace_smul, smul_eq_mul, trace_real h, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow]

def interval (m : ℕ) : Finset (Fin (m+1)) := univ.erase (Fin.last m)

theorem interval_bonds (m : ℕ) (b Δ : ℝ) :
    bonds b Δ (interval m) =
      ∑ i ∈ range m, Gibbs.Bond.pair b Δ 0 (m+1) i (i+1) := by
  have he : interval m = univ.map (Fin.castSuccEmb : Fin m ↪ Fin (m+1)) := by
    ext i
    simp only [interval, mem_erase, mem_univ, and_true, Finset.mem_map, true_and]
    constructor
    · intro h
      exact ⟨⟨i.val, Fin.val_lt_last h⟩, Fin.ext rfl⟩
    rintro ⟨j, rfl⟩
    exact Fin.castSucc_ne_last j
  rw [bonds, he, sum_map, ← Fin.sum_univ_eq_sum_range (fun i => Gibbs.Bond.pair b Δ 0 (m+1) i (i+1))]
  refine sum_congr rfl fun i _ => ?_
  change Gibbs.Bond.pair b Δ 0 (m+1) i.castSucc.val (finRotate _ i.castSucc).val = _
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
  rfl

theorem interval_raw (m : ℕ) (b z Δ : ℝ) :
    raw z Δ (interval m) b = freeExponent b z Δ (m+1) := by
  rw [raw, interval_bonds, free_sum, field_sum, Nat.add_sub_cancel]

theorem cycle_raw (hL : 2 ≤ L) (b z Δ : ℝ) :
    raw z Δ (univ : Finset (Fin L)) b = K z Δ L b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  rw [K, Gibbs.Bond.exponent, Gibbs.Bond.boundary, ite_eq_left hL, ite_eq_left rfl, ← interval_raw,
    raw, raw, bonds, bonds, interval, add_assoc]
  rw [← sum_erase_add univ (fun i : Fin (m+1) => Gibbs.Bond.pair b Δ 0 (m+1) i.val (finRotate _ i).val)
      (mem_univ (Fin.last m)), finRotate_last,
    Fin.val_last, Fin.val_zero, Nat.succ_sub_one]

#print axioms restored
#print axioms interval_raw
#print axioms cycle_raw
end XXZ.StringsIX.FiniteDifference.Pressure
