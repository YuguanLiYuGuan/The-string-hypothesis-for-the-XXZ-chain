import XXZ.PhaseFourFourierIdent
import XXZ.PhaseFourFourierBounds
import XXZ.PhaseFourFourierMeasure

/-! Uniform Fourier estimates for the logarithmic differences and their
expression in terms of the empirical measures of the lifted roots. -/
noncomputable section
open MeasureTheory Polynomial Real
open scoped Real ComplexConjugate
namespace XXZ.Step70.Harmonic
open Angles
attribute [local instance] period

lemma packet_bdd {x : ℝ} {w : Cylinder} (h : x ≠ w.1) (b : CircleAngle) :
    Bdd 2 (packet x b w) := by
  simpa only [one_add_one_eq_two, packet] using
    (kernel_bdd (slope_small h b)).sub (kernel_bdd (slope_small h (-b)))

lemma packet_coeff {x : ℝ} {w : Cylinder} (h : x ≠ w.1) (b : CircleAngle) (m : ℕ) :
    fourierCoeff (packet x b w) (m:ℤ) =
      (-(fourier m b-fourier m (-b))/(2*m)) * profile m x w := by
  rw [packet, sub_coeff (kernel_bdd (slope_small h b)) (kernel_bdd (slope_small h (-b))),
    kernel_coeff (slope_small h b),kernel_coeff (slope_small h (-b))]
  simp only [coeff,Int.natCast_nonneg,not_lt.mpr,ite_false,Int.natAbs_natCast,
    slope,mul_pow,←natural,←Complex.ofReal_pow,←Real.exp_nat_mul,
    sub_eq_add_neg b w.2,sub_eq_add_neg (-b) w.2,shift,conjugate,profile,
    fourier_neg,neg_mul,mul_neg,←map_pow]
  ring

lemma FourierSum_bdd {P : ℂ[X]} {x : ℝ} (h : Off x P) {n : ℕ} (hd : P.natDegree ≤ n)
    (b : CircleAngle) : Bdd 2 (FourierSum (lifts P) n x b) := by
  obtain ⟨hg,-⟩ := sum_bounds (f:=packet x b) (fun w hw => packet_bdd (h w hw) b)
  refine ⟨hg.1.div_const _, fun j => ?_⟩
  unfold FourierSum
  rw [show (2:ℂ)*n = ((2*(n:ℝ):ℝ):ℂ) by push_cast; rfl, div_coeff,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right (hg.2 j) (by positivity : 0 ≤ 2*(n:ℝ))).trans ?_
  rw [div_right_comm,card_lifts]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  by_cases hn : n = 0
  · simp [hn]
  rw [div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))]
  push_cast
  gcongr

lemma FourierSum_coeff {P : ℂ[X]} {x : ℝ} (h : Off x P) (n : ℕ)
    (b : CircleAngle) (m : ℕ) :
    fourierCoeff (FourierSum (lifts P) n x b) (m:ℤ) =
      (-(fourier m b-fourier m (-b))/(4*m)) * moment (empirical n (lifts P)) m x := by
  obtain ⟨-,he⟩ := sum_bounds (f:=packet x b) (fun w hw => packet_bdd (h w hw) b)
  unfold FourierSum
  rw [show (2:ℂ)*n = ((2*(n:ℝ):ℝ):ℂ) by push_cast; rfl, div_coeff,he,
    moment,empirical_eval_complex]
  have e (s : Multiset Cylinder) (hs : ∀ w ∈ s, x ≠ w.1) :
      (s.map fun w => fourierCoeff (packet x b w) (m:ℤ)).sum =
        (-(fourier m b-fourier m (-b))/(2*m)) * (s.map (profile m x)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      rw [Multiset.map_cons,Multiset.sum_cons, Multiset.map_cons,Multiset.sum_cons,
        ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy)),packet_coeff (hs w (Multiset.mem_cons_self _ _)),mul_add]
  rw [e _ h]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end XXZ.Step70.Harmonic
end
