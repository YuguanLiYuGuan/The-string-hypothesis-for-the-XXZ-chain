import XXZ.PhaseFourFourierMeasure
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Extract the mass of one angular line by the elementary Cesàro mean.
Frequency zero enters with weight 1/N and is not needed as an input. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology ComplexConjugate
namespace XXZ.Step70.Harmonic
open Angles
attribute [local instance] period

def mean (n : ℕ) (a b : CircleAngle) :=
  (n:ℝ)⁻¹ • ∑ m ∈ Finset.range n, fourier (m:ℤ) a * fourier (-(m:ℤ)) b

theorem mean_le (n : ℕ) (a b : CircleAngle) : ‖mean n a b‖ ≤ 1 := by
  rw [mean,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans ?_
  simp only [norm_mul,unitary,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  by_cases hn : n = 0
  · simp [hn]
  rw [inv_mul_cancel₀ (by positivity)]

lemma mean_eq (n : ℕ) (a b : CircleAngle) :
    mean n a b = (n:ℝ)⁻¹ • ∑ m ∈ Finset.range n, fourier 1 (a-b) ^ m := by
  simp only [mean,natural,mul_pow,map_pow, sub_eq_add_neg,shift,conjugate,fourier_neg]

lemma mean_limit (a b : CircleAngle) :
    Tendsto (fun n => mean n a b) atTop (𝓝 (if b=a then (1:ℂ) else 0)) := by
  simp only [mean_eq]
  by_cases he : b=a
  · rw [if_pos he,he,sub_self]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [Complex.real_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  simp only [he,↓reduceIte]
  let z := fourier 1 (a-b)
  have hz : z ≠ 1 := by
    intro hz
    apply he
    symm
    apply sub_eq_zero.mp
    apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
    apply Subtype.ext
    simpa [z,fourier_one] using hz
  have hd : Tendsto (fun n : ℕ => ((n:ℂ)⁻¹)*(z^n-1)) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).zero_mul_isBoundedUnder_le
    refine ⟨2, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards with n
    change ‖z^(n:ℕ)-1‖ ≤ _
    apply (norm_sub_le _ _).trans
    rw [norm_pow,unitary,one_pow,norm_one,one_add_one_eq_two]
  have H := hd.div_const (z-1)
  rw [zero_div] at H
  exact H.congr' (Eventually.of_forall fun n => by
    change _ = (n:ℝ)⁻¹ • ∑ m ∈ Finset.range n, z^m
    rw [geom_sum_eq hz,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,mul_div_assoc])

end XXZ.Step70.Harmonic
end
