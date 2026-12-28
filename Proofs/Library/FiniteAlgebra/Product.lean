import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! The product formula used in step 61, fixed real specialization, §3.
Only the local inverse of the exponential at zero is used. -/
noncomputable section
open Filter NormedSpace
open scoped Topology
namespace XXZ.Step61
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℚ R] [CompleteSpace R]

theorem product_limit (X Y : R) :
    Tendsto (fun n : ℕ => (exp ((n:ℝ)⁻¹ • X) * exp ((n:ℝ)⁻¹ • Y))^n)
      atTop (𝓝 (exp (X+Y))) := by
  let e := ContinuousLinearEquiv.refl ℝ R
  have hf : HasStrictFDerivAt exp (e : R →L[ℝ] R) 0 := hasStrictFDerivAt_exp_zero
  let l := hf.localInverse exp e 0
  let p (t : ℝ) := exp (t • X) * exp (t • Y)
  have h0 : p 0 = exp (0:R) := by simp [p]
  have hp : HasDerivAt p (X+Y) 0 := by
    simpa [p] using! (hasDerivAt_exp_smul_const X (0:ℝ)).mul
      (hasDerivAt_exp_smul_const Y (0:ℝ))
  have hl : HasDerivAt (l ∘ p) (X+Y) 0 :=
    hf.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have h1 : l (p 0) = 0 := by rw [h0]; exact hf.localInverse_apply_image
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    change 0 < (n:ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast hn)
  have hg : Tendsto (fun n : ℕ => (n:ℝ) • l (p (n:ℝ)⁻¹)) atTop (𝓝 (X+Y)) := by
    simpa only [Function.comp_def,zero_add,h1,sub_zero,inv_inv] using
      hl.tendsto_slope_zero_right.comp ht
  have hcont : Tendsto (fun n : ℕ => p (n:ℝ)⁻¹) atTop (𝓝 (exp (0:R))) := by
    rw [← h0]
    exact hp.continuousAt.tendsto.comp tendsto_inv_atTop_nhds_zero_nat
  have hv : ContinuousAt exp (X+Y) := (exp_continuous : Continuous (exp : R → R)).continuousAt
  apply (hv.tendsto.comp hg).congr'
  filter_upwards [hcont.eventually hf.eventually_right_inverse] with n hn
  change exp (l (p (n:ℝ)⁻¹)) = _ at hn
  change exp ((n:ℝ) • l (p (n:ℝ)⁻¹)) = (p (n:ℝ)⁻¹)^n
  rw [Nat.cast_smul_eq_nsmul,exp_nsmul,hn]

end XXZ.Step61
