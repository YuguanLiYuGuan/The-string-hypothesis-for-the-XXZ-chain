import XXZ.ArithmeticWeak
import XXZ.ArithmeticConstants
import XXZ.ArithmeticAngles

/-! Bounds inferred from the logarithmic inequality. The support premise is explicit. -/
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace XXZ.Arithmetic


variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

theorem RootLimit.chebyshev (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    {s : ℕ} (hs : 0 < s) :
    (∀ᵐ z ∂(μ : Measure ℂ), test (angleQ s) z ≠ 0) ∧
    Integrable (fun z => Real.log (test (angleQ s) z)) (μ : Measure ℂ) ∧
    0 ≤ ∫ z, Real.log (test (angleQ s) z) ∂(μ : Measure ℂ) :=
  d.log_test _ (fun n => (hr n).angleQ hs)

theorem RootLimit.test_mass (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (Q : ℤ[X]) (hQ : ∀ z, (polyC Q).eval z = 0 → z.im = 0)
    {a C : ℝ} (ha : 0 < a) (ha' : a < 1) (hC : 1 ≤ C)
    (hu : ∀ᵐ z ∂(μ : Measure ℂ), test Q z ≤ C) :
    Real.log (1/a) / Real.log (C/a) ≤ (μ : Measure ℂ).real {z | a < test Q z} :=
  mass_bound _ _ (continuous_test Q) (d.log_real_test hr Q hQ) (fun _ => norm_nonneg _)
    ha ha' hC hu

theorem RootLimit.quarter_mass (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (hS : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀) :
    (3793:ℝ)/10000 ≤ (μ : Measure ℂ).real {z | 1/4 < ‖z‖} := by
  have e : {z | 1/4 < ‖z‖} = {z : ℂ | 1/2 < test X z} := by
    ext z
    simp only [Set.mem_ofPred_eq, test, polyC, map_X, eval_X, norm_mul, Complex.norm_ofNat]
    constructor <;> intro h <;> linarith
  rw [e]
  exact percent_X.trans (d.test_mass hr X
    (fun z h => by simp [polyC] at h; simp [h])
    (by norm_num) (by norm_num) one_le_two_radius
    (hS.mono fun _ hz => norm_X_le hz))

theorem RootLimit.fifth_mass (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (hS : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀) :
    (1258:ℝ)/10000 ≤ (μ : Measure ℂ).real {z | 1/2 < ‖16*z^4 - 12*z^2 + 1‖} := by
  have e : {z : ℂ | 1/2 < ‖16*z^4 - 12*z^2 + 1‖} = {z | 1/2 < test testFive z} := by
    ext z
    simp only [Set.mem_ofPred_eq, test, polyC, testFive_eval,
      show (2 * z) ^ 4 - 3 * (2 * z) ^ 2 + 1 = 16 * z ^ 4 - 12 * z ^ 2 + 1 by ring]
  rw [e]
  exact percent_testFive.trans (d.test_mass hr testFive
    (fun _ h => testFive_root_real h) (by norm_num) (by norm_num) one_le_five_bound
    (hS.mono fun _ hz => norm_testFive_le hz))

end XXZ.Arithmetic

