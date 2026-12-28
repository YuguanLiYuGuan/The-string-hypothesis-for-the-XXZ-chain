import ComplexPairTrace
import StringsIX.EnergyIXTrace

/-! Inserting an observable in the free-end trace with complex b and z.
The interaction and the field commute, so the imaginary parts contribute
a unitary factor. The observable itself need not conserve particle number. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Gibbs.Centered Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 900000

def pairNumerator (Δ : ℝ) {n : ℕ} (X : Physical n) (v : ℂ × ℂ) : ℂ :=
  (NormedSpace.exp (v.1 • freeExponent 1 0 Δ n + v.2 • centeredNumber n) * X).trace

theorem pairNumerator_analytic (Δ : ℝ) {n : ℕ} (X : Physical n) (v : ℂ × ℂ) :
    AnalyticAt ℂ (pairNumerator Δ X) v := by
  let T := (Matrix.traceLinearMap (Bits n) ℂ ℂ).toContinuousLinearMap
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      p.1 • freeExponent 1 0 Δ n + p.2 • centeredNumber n) v :=
    (analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const)
  exact (T.analyticAt _).comp (((NormedSpace.exp_analytic _).comp ha).mul
    (analyticAt_const (v := X)))

private theorem pairExponent_real (b Δ z : ℝ) (n : ℕ) :
    (b : ℂ) • freeExponent 1 0 Δ n + (z : ℂ) • centeredNumber n = freeExponent b z Δ n := by
  rw [Complex.coe_smul, Complex.coe_smul, Energy.free_split b z Δ n, add_comm]
  rfl

theorem pairNumerator_ratio (b Δ z : ℝ) {n : ℕ} (X : Physical n) :
    pairNumerator Δ X (b,z) / matrixPairZ Δ n (b,z) = mean (freeExponent b z Δ n) X := by
  rw [matrixPairZ_partition, pairNumerator, pairExponent_real, mean, state, Gibbs.normalized,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm, partition]

private theorem pairExponent_parts (Δ : ℝ) (n : ℕ) (v : ℂ × ℂ) :
    v.1 • freeExponent 1 0 Δ n + v.2 • centeredNumber n =
      freeExponent v.1.re v.2.re Δ n + Complex.I • freeExponent v.1.im v.2.im Δ n := by
  rw [← pairExponent_real v.1.re, ← pairExponent_real v.1.im, smul_add, smul_smul,
    smul_smul, add_add_add_comm, ← add_smul, ← add_smul, mul_comm Complex.I,
    mul_comm Complex.I, Complex.re_add_im, Complex.re_add_im]

private theorem freeExponent_commute (b z c w Δ : ℝ) (n : ℕ) :
    Commute (freeExponent b z Δ n) (freeExponent c w Δ n) := by
  have hc : Commute (centeredNumber n) (Energy.bonds Δ n) := by
    simpa using Energy.commutes 1 Δ n
  rw [Energy.free_split, Energy.free_split]
  apply Commute.add_left
  · exact (((Commute.refl (centeredNumber n)).smul_right w).add_right
      (hc.smul_right c)).smul_left z
  · exact ((hc.symm.smul_right w).add_right
      ((Commute.refl (Energy.bonds Δ n)).smul_right c)).smul_left b

private theorem exp_imaginary_unitary {n : ℕ} {K : Physical n} (hk : IsSelfAdjoint K) :
    NormedSpace.exp (Complex.I • K) ∈ unitary (Physical n) := by
  have hs : star (Complex.I • K) = -(Complex.I • K) := by
    rw [star_smul, hk.star_eq, Complex.star_def, Complex.conj_I, neg_smul]
  constructor
  · rw [NormedSpace.star_exp, hs, ← Matrix.exp_add_of_commute _ _
      (Commute.refl (Complex.I • K)).neg_left, neg_add_cancel, NormedSpace.exp_zero]
  · rw [NormedSpace.star_exp, hs, ← Matrix.exp_add_of_commute _ _
      (Commute.refl (Complex.I • K)).neg_right, add_neg_cancel, NormedSpace.exp_zero]

theorem norm_pairNumerator_le (Δ : ℝ) {n : ℕ} (X : Physical n) (v : ℂ × ℂ) :
    ‖pairNumerator Δ X v‖ ≤ partition (freeExponent v.1.re v.2.re Δ n) * ‖X‖ := by
  let K := freeExponent v.1.re v.2.re Δ n
  let U := NormedSpace.exp (Complex.I • freeExponent v.1.im v.2.im Δ n)
  have hk : IsSelfAdjoint K := free_self _ _ _ _
  have hp := partition_pos hk
  have hu : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary
    (exp_imaginary_unitary (free_self v.1.im v.2.im Δ n))
  have h := (norm_state_trace hk (U * X)).trans (norm_mul_le _ _)
  rw [hu, one_mul, state, Gibbs.normalized, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, ← partition, Real.norm_of_nonneg hp.le] at h
  rw [pairNumerator, pairExponent_parts, Matrix.exp_add_of_commute _ _
    ((freeExponent_commute _ _ _ _ _ _).smul_right Complex.I), Matrix.mul_assoc]
  exact (inv_mul_le_iff₀ hp).mp h

#print axioms pairNumerator_analytic
#print axioms pairNumerator_ratio
#print axioms norm_pairNumerator_le
end XXZ.AnnalsGibbs.Original
