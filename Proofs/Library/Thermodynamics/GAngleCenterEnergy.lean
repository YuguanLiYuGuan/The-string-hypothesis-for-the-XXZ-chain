import XXZ.PhaseFourGAngleCenter
import XXZ.PhaseFourGAngleLogProduct

/-! Step 70 determinant §6, last term in (21). Push the centre density
forward and control its logarithmic energy uniformly in the numerator. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace XXZ.Step70.Angles

def centerMeasure (p s : ℕ) : Measure ℝ :=
  Measure.map (centerImage p s)
    (positiveAxis.withDensity fun x => ENNReal.ofReal (centerDensity s x))

def centerEnergy (p s : ℕ) :=
  ∫ z : ℝ × ℝ, log |z.1-z.2| ∂((centerMeasure p s).prod (centerMeasure p s))

def centerIntegrand (p s : ℕ) (z : ℝ × ℝ) :=
  centerDensity s z.1 * centerDensity s z.2 * log |centerImage p s z.1 - centerImage p s z.2|

theorem centerEnergy_integral (p : ℕ) {s : ℕ} (hs : 1 < s) :
    centerEnergy p s = ∫ z, centerIntegrand p s z ∂positivePair := by
  have hm : Measurable (centerImage p s) := by unfold centerImage; fun_prop
  have hd : Measurable (fun x => ENNReal.ofReal (centerDensity s x)) :=
    (measurable_const.mul (densityKernel_measurable _)).ennreal_ofReal
  have hp := (centerDensity_data hs).2.1
  have hlog : Measurable (fun z : ℝ × ℝ => log |z.1-z.2|) := by fun_prop
  have hprod : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (centerDensity s z.1) *
      ENNReal.ofReal (centerDensity s z.2)) :=
    (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  rw [centerEnergy,centerMeasure,Measure.map_prod_map _ _ hm hm,
    integral_map (hm.prodMap hm).aemeasurable hlog.aestronglyMeasurable,prod_withDensity hd hd,
    integral_withDensity_eq_integral_toReal_smul
      hprod
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Prod.map,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hp z.1).le,ENNReal.toReal_ofReal (hp z.2).le,smul_eq_mul,centerIntegrand]

def centerBound := 32*densityBound (1/2)^2 * ∫ z, weightedPair z ∂positivePair

theorem centerIntegrand_bound (p : ℕ) {s : ℕ} (hs : 1 < s) :
    ∀ᵐ z ∂positivePair, ‖centerIntegrand p s z‖ ≤
       (32*densityBound (1/2)^2/(s:ℝ)^3) * weightedPair z := by
  filter_upwards [positivePair_ae] with z hz
  have h0 : 0 < s := by omega
  have h1 : 0 < (s:ℝ) := by exact_mod_cast h0
  have h2 := densityBound_pos (show (1:ℝ)/2 ∈ Ico (0:ℝ) 1 by constructor <;> norm_num)
  have h3 := logCenter_bound p h0 hz.1 hz.2.1 hz.2.2
  rw [Real.norm_eq_abs,centerIntegrand,abs_mul,abs_mul,weightedPair]
  refine (mul_le_mul (mul_le_mul (centerDensity_bound hs z.1) (centerDensity_bound hs z.2)
    (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem centerEnergy_bound (p : ℕ) {s : ℕ} (hs : 1 < s) :
    |centerEnergy p s| ≤ centerBound/(s:ℝ)^3 := by
  have h := norm_integral_le_of_norm_le
    (weightedPair_positive_integrable.const_mul (32*densityBound (1/2)^2/(s:ℝ)^3))
    (centerIntegrand_bound p hs)
  rw [centerEnergy_integral p hs,← Real.norm_eq_abs]
  rw [integral_const_mul] at h
  exact h.trans_eq (by unfold centerBound; ring)

theorem centerCorrection_tendsto {ι : Type*} {l : Filter ι} (p : ι → ℕ)
    {s : ι → ℕ} (hs : Tendsto s l atTop) :
    Tendsto (fun i => (s i:ℝ)/4 * centerEnergy (p i) (s i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => centerBound/4 / (s i:ℝ)^2) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (α := ℝ) (by norm_num : (2:ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hs))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hs.eventually (eventually_gt_atTop 1)] with i hi
  have h : 0 < (s i:ℝ) := by exact_mod_cast (show 0 < s i by omega)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < (s i:ℝ)/4)]
  exact (mul_le_mul_of_nonneg_left (centerEnergy_bound (p i) hi)
    (by positivity : 0 ≤ (s i:ℝ)/4)).trans_eq (by field_simp)

end XXZ.Step70.Angles
