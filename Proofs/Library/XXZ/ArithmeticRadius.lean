import XXZ.ArithmeticMass
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace XXZ.Arithmetic

/-! The conservative entries in the table of §4, using only the original root bound. -/

def coarseRadius : ℝ := 2^31 + 1 / 2^33

private theorem ratio_floor {x : ℝ} {p q : ℕ} (hq : 0 < q) (hx : 1 < x)
    (h : x ^ p ≤ (2:ℝ) ^ q) :
    (p:ℝ)/q ≤ Real.log (1/(1/2:ℝ)) / Real.log x := by
  rw [show 1 / (1 / 2 : ℝ) = 2 by norm_num]
  have ht := Real.log_le_log (pow_pos (lt_trans zero_lt_one hx) p) h
  rw [Real.log_pow, Real.log_pow] at ht
  rw [div_le_div_iff₀ (by exact_mod_cast hq) (Real.log_pos hx)]
  exact ht.trans_eq (mul_comm _ _)

set_option exponentiation.threshold 10001 in
private theorem fraction_one :
    (303:ℝ)/10000 ≤ Real.log (1/(1/2:ℝ)) / Real.log (2 * coarseRadius / (1/2)) := by
  refine le_trans ?_ (ratio_floor (p := 303) (q := 10000) (by decide) ?_ ?_)
  · norm_num
  · norm_num [coarseRadius]
  · norm_num [coarseRadius]

set_option exponentiation.threshold 300 in
private theorem fraction_five :
    (77:ℝ)/10000 ≤ Real.log (1/(1/2:ℝ)) /
      Real.log ((16 * coarseRadius ^ 4 + 12 * coarseRadius ^ 2 + 1) / (1/2)) := by
  refine le_trans ?_ (ratio_floor (p := 2) (q := 259) (by decide) ?_ ?_)
  · norm_num
  · norm_num [coarseRadius]
  · norm_num [coarseRadius]

variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

theorem RootLimit.coarse_mass (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (hb : ∀ n, ∀ z ∈ (polyC (P n)).roots, ‖z/2‖ ≤ coarseRadius) :
    (303:ℝ)/10000 ≤ (μ : Measure ℂ).real {z | 1/4 < ‖z‖} ∧
    (77:ℝ)/10000 ≤ (μ : Measure ℂ).real {z | 1/2 < ‖16*z^4 - 12*z^2 + 1‖} := by
  have hu := d.ae_le (fun z => ‖z‖) continuous_norm hb
  constructor
  · have e : {z | 1/4 < ‖z‖} = {z : ℂ | 1/2 < test X z} := by
      ext z
      simp only [Set.mem_ofPred_eq, test, polyC, map_X, eval_X, norm_mul, Complex.norm_ofNat]
      constructor <;> intro h <;> linarith
    rw [e]
    refine fraction_one.trans (d.test_mass hr X
      (fun z h => by simp [polyC] at h; simp [h]) (by norm_num) (by norm_num)
      (by norm_num [coarseRadius]) ?_)
    filter_upwards [hu] with z hz
    simpa only [test,polyC,map_X,eval_X,norm_mul,Complex.norm_ofNat] using
      mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)
  · have e' (z : ℂ) : test testFive z = ‖16*z^4 - 12*z^2 + 1‖ := by
      rw [test,polyC,testFive_eval]
      congr 1
      ring
    simp_rw [← e']
    refine fraction_five.trans (d.test_mass hr testFive (fun _ h => testFive_root_real h)
      (by norm_num) (by norm_num) (by norm_num [coarseRadius]) ?_)
    filter_upwards [hu] with z hz
    rw [e']
    calc
      _ ≤ ‖16 * z ^ 4 - 12 * z ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖16 * z ^ 4‖ + ‖12 * z ^ 2‖ + ‖(1 : ℂ)‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat, norm_one]
        gcongr

theorem RootLimit.geometric_mean (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n)) :
    Integrable (fun z => Real.log ‖z‖) (μ : Measure ℂ) ∧
    1/2 ≤ Real.exp (∫ z, Real.log ‖z‖ ∂(μ : Measure ℂ)) := by
  have h := d.log_real_test hr X (fun z hz => by simp [polyC] at hz; simp [hz])
  have e : (fun z => Real.log ‖z‖) =ᵐ[(μ : Measure ℂ)]
      (fun z => Real.log (test X z) - Real.log 2) := by
    filter_upwards [h.1] with z hz
    simp only [test, polyC, map_X, eval_X, norm_mul, Complex.norm_ofNat] at hz ⊢
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (right_ne_zero_of_mul hz)]
    ring
  refine ⟨(h.2.1.sub (integrable_const _)).congr e.symm, ?_⟩
  rw [integral_congr_ae e,integral_sub h.2.1 (integrable_const _),integral_const,
      probReal_univ,one_smul, ← Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1/2),
      Real.log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
  linarith [h.2.2]

end XXZ.Arithmetic

