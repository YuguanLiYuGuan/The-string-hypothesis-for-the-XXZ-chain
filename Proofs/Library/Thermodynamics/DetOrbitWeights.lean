import XXZ.PhaseFourDetOrbitProjection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Step 65 orbit §2. The weights are b^(2i), where
b=(1+|z|²)^(1/(2s)). Differentiate the weights using i/s ≤ 1.
This avoids constants depending exponentially on is. -/
noncomputable section
open Complex Polynomial
open scoped Real ComplexConjugate
namespace XXZ.Step65.Orbits.Annulus
variable {z v : ℂ} {p : ℝ} {s : ℕ}

def weight (p : ℝ) (z : ℂ) : ℂ := ((1+‖z‖^2 : ℝ)^p : ℝ)

theorem weight_smooth (p : ℝ) : ContDiff ℝ 1 (weight p) := by
  have h : ContDiff ℝ 1 (fun z : ℂ => 1+‖z‖^2) := contDiff_const.add (contDiff_norm_sq ℝ)
  exact ofRealCLM.contDiff.comp (h.rpow_const_of_ne (p:=p) fun z => by positivity)

theorem weight_apply (p : ℝ) (z v : ℂ) :
    fderiv ℝ (weight p) z v =
      ((p * (1+‖z‖^2)^(p-1) * (2 * inner ℝ z v) : ℝ) : ℂ) := by
  have hpos : 0 < 1+‖z‖^2 := by positivity
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add (1:ℝ)).rpow_const
    (p:=p) (Or.inl hpos.ne')
  have ht := ofRealCLM.hasFDerivAt.comp z h
  change fderiv ℝ (ofRealCLM ∘ (fun z : ℂ => (1+‖z‖^2)^p)) z v = _
  rw [ht.fderiv,ContinuousLinearMap.comp_apply,ofRealCLM_apply]
  simp only [smul_apply,add_apply,smul_eq_mul,innerSL_apply_apply,two_smul,←two_mul]

theorem weight_real (hp : 0 ≤ p) (hp' : p ≤ 1) {x y : ℝ} (hy : |y| ≤ x) :
    (1+x) * |p * (1+x^2)^(p-1) * (2*y)| ≤ 4 * |(1+x^2)^p| := by
  have hx := (abs_nonneg _).trans hy
  have hpos : 0 < 1+x^2 := by positivity
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (Real.rpow_nonneg hpos.le _),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.rpow_sub_one hpos.ne']
  apply le_trans (b:=(1+x) * ((1 * ((1+x^2)^p/(1+x^2))) * (2 * x)))
  · gcongr
  rw [one_mul]
  have hs : (1+x)*(2*x) ≤ 4*(1+x^2) := by nlinarith [sq_nonneg (x-1)]
  have hb := mul_le_mul_of_nonneg_right hs (show 0 ≤ (1+x^2)^p by positivity)
  field_simp
  linarith only [hs,hb]

theorem weight_derivative (hp : 0 ≤ p) (hp' : p ≤ 1) (z : ℂ) (hv : ‖v‖ = 1) :
    (1+‖z‖)*‖fderiv ℝ (weight p) z v‖ ≤ 4 * ‖weight p z‖ := by
  rw [weight_apply,weight,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  apply weight_real hp hp'
  simpa [hv] using norm_inner_le_norm (𝕜:=ℝ) z v

theorem weight_area (hp : 0 ≤ p) (hp' : p ≤ 1) (z : ℂ) :
    (1+‖z‖)*‖area (weight p) z‖ ≤ 8*‖weight p z‖ := by
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ 1+‖z‖)).trans
  rw [norm_smul,norm_I,one_mul,mul_add]
  linarith [weight_derivative hp hp' z (norm_one (α:=ℂ)),weight_derivative hp hp' z norm_I]

theorem poly_conj_area (P : ℂ[X]) (z : ℂ) :
    ‖area (fun w => conj (P.eval w)) z‖ ≤ 2*‖(derivative P).eval z‖ := by
  have h := conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
    ((P.hasDerivAt z).hasFDerivAt.restrictScalars ℝ)
  change ‖area (conjCLE.toContinuousLinearMap ∘ (fun w => P.eval w)) z‖ ≤ _
  unfold area
  rw [h.fderiv]
  apply (norm_sub_le _ _).trans
  change ‖I • conj ((1:ℂ)*(derivative P).eval z)‖ + ‖conj (I*(derivative P).eval z)‖ ≤ _
  rw [norm_smul,norm_I,norm_conj,norm_conj,norm_mul I,norm_I,one_mul,one_mul,one_mul,two_mul]

end XXZ.Step65.Orbits.Annulus
