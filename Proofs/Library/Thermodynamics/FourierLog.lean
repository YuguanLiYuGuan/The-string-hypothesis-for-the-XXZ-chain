import XXZ.PhaseFourGAngleLineMeasure
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Step 70, (10) in nonzero angular frequencies. We work off the
countable set of real coordinates of the finite lifts. -/
noncomputable section
open Real Complex MeasureTheory AddCircle
open scoped ComplexConjugate
namespace XXZ.Step70.Harmonic
open Angles
local instance period : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

def kernel (c : ℂ) (θ : CircleAngle) : ℂ := (Real.log ‖1-c*fourier 1 θ‖ : ℝ)
def coeff (c : ℂ) (j : ℤ) : ℂ :=
  if j < 0 then -(conj c)^j.natAbs / (2*j.natAbs) else -c^j.natAbs / (2*j.natAbs)

lemma unitary (j : ℤ) (θ : CircleAngle) : ‖fourier j θ‖ = 1 := by simp
lemma natural (n : ℕ) (θ : CircleAngle) : fourier n θ = fourier 1 θ ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, fourier_zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih,pow_succ]
lemma shift (m : ℤ) (θ ψ : CircleAngle) :
    fourier m (θ+ψ) = fourier m θ * fourier m ψ := by
  simp only [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]
lemma conjugate (m : ℤ) (θ : CircleAngle) : fourier m (-θ) = conj (fourier m θ) := by
  rw [←fourier_neg]
  simp only [fourier_apply,smul_neg,neg_smul]

variable {c : ℂ} (hc : ‖c‖ < 1)
include hc

lemma kernel_continuous : Continuous (kernel c) := by
  unfold kernel
  refine Complex.continuous_ofReal.comp (Continuous.log (by fun_prop : Continuous (fun θ : CircleAngle => ‖1-c*fourier 1 θ‖)) ?_)
  intro θ
  have h : ‖c*fourier 1 θ‖ < 1 := by rw [norm_mul, unitary, mul_one];exact hc
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun he => by rw [←he,norm_one] at h;exact h.false))

set_option maxHeartbeats 460000 in
lemma series (θ : CircleAngle) :
    HasSum (fun j : ℤ => fourier j θ • coeff c j) (kernel c θ) := by
  let z := c*fourier 1 θ
  have hz : ‖z‖ < 1 := by unfold z; rw [norm_mul,unitary,mul_one];exact hc
  have h₁ : HasSum (fun n : ℕ => fourier n θ • coeff c n) (-Complex.log (1-z)*(-1/2)) := by
    convert (Complex.hasSum_taylorSeries_neg_log hz).mul_right (-1/2) using 1
    funext n
    rw [coeff,ite_eq_right (by omega),Int.natAbs_natCast,smul_eq_mul,natural]
    dsimp only [z]
    rw [mul_pow]
    ring
  have h₂ : HasSum (fun n : ℕ => fourier (-(n+1)) θ • coeff c (-(n+1)))
      (conj (-Complex.log (1-z))*(-1/2)) := by
    convert (Complex.hasSum_conj'.mpr (Complex.hasSum_taylorSeries_neg_log' hz)).mul_right
      (-1/2) using 1
    funext n
    rw [coeff,ite_eq_left (by omega),smul_eq_mul,fourier_neg,←Nat.cast_succ,
      Int.natAbs_neg, Int.natAbs_natCast,natural]
    dsimp only [z]
    simp only [map_pow,map_mul,mul_pow,Nat.cast_succ,pow_succ,div_eq_mul_inv,mul_inv_rev]
    simp only [map_inv₀,map_add,map_natCast,map_one]
    ring
  have he : kernel c θ = -Complex.log (1-z)*(-1/2) + conj (-Complex.log (1-z))*(-1/2) := by
    change (Real.log ‖1-z‖:ℂ) = _
    rw [←Complex.log_re, map_neg]
    generalize Complex.log (1-z) = w
    apply Complex.ext <;> simp
    ring
  rw [he]
  exact HasSum.of_nat_of_neg_add_one h₁ h₂

theorem kernel_coeff : fourierCoeff (kernel c) = coeff c :=
  fourierCoeff_eq_of_hasSum (series hc)

end XXZ.Step70.Harmonic
end
