import XXZ.PhaseFourFourierSamples
import XXZ.PhaseFourFourierTail
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The monic coefficient estimate gives compactness on the cylinder
without adding points at infinity. -/
noncomputable section
open MeasureTheory Real Filter Set Polynomial
open scoped Topology ENNReal NNReal
namespace XXZ.Step70.Harmonic
open Angles
attribute [local instance] period

lemma empirical_mass {n : ℕ} {P : ℂ[X]} (hp : P.natDegree ≤ n) :
    (empirical n (lifts P)).mass ≤ 2 := by
  rw [← NNReal.coe_le_coe]
  change (empirical n (lifts P) : Measure Cylinder).real univ ≤ _
  simp only [empirical,FiniteMeasure.toMeasure_mk,Measure.real,smul_apply,smul_eq_mul,atoms_univ,
    card_lifts,ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (n:ℝ)⁻¹),
    ENNReal.toReal_natCast,NNReal.coe_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  by_cases hn : n=0
  · simp [hn]
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ)<n),mul_comm (n:ℝ)]
  gcongr <;> norm_num

lemma empirical_first {n : ℕ} {P : ℂ[X]} {b : ℝ} (hb : 0 ≤ b) (hp : P.Monic)
    (hn : P.natDegree ≤ n) (h : ∀ k, ‖P.coeff k‖ ≤ exp (b*n)) :
    ∫ w, |w.1| ∂(empirical n (lifts P):Measure Cylinder) ≤ 2*(log 7 + (1+b)) := by
  have hv := log_nonneg (by norm_num : (1:ℝ) ≤ 7)
  rw [empirical_eval,smul_eq_mul]
  by_cases hn' : n=0
  · rw [hn'];simp only [Nat.cast_zero,inv_zero,zero_mul];positivity
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ)<n)]
  exact (lift_sum P hp).trans (by
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (P.natDegree:ℝ)≤n) hv,
      log_bound hp hn h])

lemma compact_tail (s : Samples) (i : ℕ) {b : ℝ} (hb : 0 < b)
    (hh : ∫ w, |w.1| ∂(s.roots i:Measure Cylinder) ≤ b) (j : ℕ) :
    s.roots i ((Icc (-(j+1:ℝ)*b) ((j+1:ℝ)*b)) ×ˢ (univ : Set CircleAngle))ᶜ ≤
      ((j:ℝ≥0)+1)⁻¹ := by
  let μ := (s.roots i:Measure Cylinder)
  let r : ℝ := (j+1:ℝ)*b
  have hr : 0 < r := by unfold r;positivity
  have ht : Integrable (fun w : Cylinder => |w.1|) μ :=
    (atom_integrable _ _).smul_measure ENNReal.ofReal_ne_top
  have hi := (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun w => abs_nonneg _) ht r).trans hh
  rw [← NNReal.coe_le_coe,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_one,
    ← FiniteMeasure.measureReal_eq_coe_coeFn]
  trans μ.real {w | r ≤ |w.1|}
  · apply measureReal_mono
    swap
    · exact measure_ne_top _ _
    intro w hw
    simp only [mem_compl_iff,mem_prod,mem_univ,and_true,mem_Icc] at hw
    change r ≤ |w.1|
    apply le_of_not_gt
    intro h
    exact hw (by simpa only [r,neg_mul] using abs_le.mp h.le)
  rw [← mul_le_mul_iff_right₀ hr]
  apply hi.trans
  unfold r
  exact le_of_eq (by push_cast;field_simp)

end XXZ.Step70.Harmonic
end
