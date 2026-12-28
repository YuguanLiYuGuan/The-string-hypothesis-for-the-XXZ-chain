import XXZ.ArithmeticCircle

/-! The two-point lift of a measure on the interval to the circle.
The variable on the interval is Δ. The logarithmic integral uses X = 2Δ. -/
noncomputable section
open MeasureTheory AddCircle
open scoped ComplexConjugate Real ENNReal
namespace XXZ.Arithmetic

local instance instTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * π)

/-- Projection onto the real diameter in the complex Δ-plane. -/
def realProjection (x : 𝕋) : ℂ := ((x.toCircle : ℂ).re : ℂ)

theorem continuous_realProjection : Continuous realProjection := by
  have ht : Continuous (fun x : 𝕋 => (x.toCircle : ℂ)) :=
    continuous_induced_dom.comp continuous_toCircle
  exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp ht)

/-- The arcsine law as the projection of the uniform probability on the circle. -/
def arcsineLaw : Measure ℂ := (haarAddCircle (T := 2 * π)).map realProjection

/-- Choose the lift with nonnegative imaginary part. -/
def upperLift (z : ℂ) : 𝕋 := ((Real.arccos z.re : ℝ) : 𝕋)

theorem continuous_upperLift : Continuous upperLift :=
  (AddCircle.continuous_mk' (2 * π)).comp (Real.continuous_arccos.comp Complex.continuous_re)

theorem realProjection_neg (x : 𝕋) : realProjection (-x) = realProjection x := by
  simp only [realProjection, toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_re]

theorem realProjection_upperLift (z : ℂ) (h : z.im = 0 ∧ ‖z‖ ≤ 1) :
    realProjection (upperLift z) = z := by
  obtain ⟨lo, hi⟩ := abs_le.mp ((Complex.abs_re_le_norm z).trans h.2)
  have hh := z.re_add_im
  rw [h.1, Complex.ofReal_zero, zero_mul, add_zero] at hh
  simpa [upperLift, realProjection, toCircle_apply_mk, div_self Real.two_pi_pos.ne',
    Circle.coe_exp, Complex.exp_re, Real.cos_arccos lo hi] using hh

/-- Divide the mass equally between the two angles with this cosine. -/
def twoPointLift (ν : Measure ℂ) : Measure 𝕋 :=
  (2 : ℝ≥0∞)⁻¹ • (ν.map upperLift + ν.map (fun z => -upperLift z))

theorem twoPointLift_neg (ν : Measure ℂ) :
    MeasurePreserving (fun x : 𝕋 => -x) (twoPointLift ν) (twoPointLift ν) := by
  have hn : Measurable (fun x : 𝕋 => -x) := continuous_neg.measurable
  refine ⟨hn, ?_⟩
  rw [twoPointLift, Measure.map_smul _ hn.aemeasurable, Measure.map_add _ _ hn,
    Measure.map_map hn continuous_upperLift.measurable,
    Measure.map_map hn (show Measurable (fun z => -upperLift z) from continuous_upperLift.neg.measurable)]
  simp only [Function.comp_def, neg_neg, add_comm]

theorem twoPointLift_projection (ν : Measure ℂ) (hs : ∀ᵐ z ∂ν, z.im = 0 ∧ ‖z‖ ≤ 1) :
    MeasurePreserving realProjection (twoPointLift ν) ν := by
  have h₁ : realProjection ∘ upperLift =ᵐ[ν] id :=
    hs.mono fun z hz => realProjection_upperLift z hz
  have h₂ : realProjection ∘ (fun z => -upperLift z) =ᵐ[ν] id :=
    hs.mono fun z hz => (realProjection_neg _).trans (realProjection_upperLift z hz)
  have hp := continuous_realProjection.measurable
  refine ⟨hp, ?_⟩
  rw [twoPointLift, Measure.map_smul _ hp.aemeasurable, Measure.map_add _ _ hp,
    Measure.map_map hp continuous_upperLift.measurable,
    Measure.map_map hp (show Measurable (fun z => -upperLift z) from continuous_upperLift.neg.measurable), Measure.map_congr h₁,
    Measure.map_congr h₂, Measure.map_id, ← two_smul ℝ≥0∞ ν, ← mul_smul,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]

private theorem realProjection_twice (x : 𝕋) :
    2 * realProjection x = (x.toCircle : ℂ) + conj (x.toCircle : ℂ) := by
  rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

private theorem circle_mul_conj (x : Circle) : (x : ℂ) * conj (x : ℂ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

theorem projected_log_split (x y : 𝕋) (hne : realProjection x ≠ realProjection y) :
    Real.log ‖2 * realProjection x - 2 * realProjection y‖ =
      circleLogDist (x, y) + circleLogDist (x, -y) := by
  have ha :
      (x.toCircle : ℂ) * (2 * realProjection x - 2 * realProjection y) =
        ((x.toCircle : ℂ) - (y.toCircle : ℂ)) * ((x.toCircle : ℂ) - ((-y).toCircle : ℂ)) := by
    rw [realProjection_twice, realProjection_twice, toCircle_neg, Circle.coe_inv_eq_conj]
    linear_combination circle_mul_conj x.toCircle - circle_mul_conj y.toCircle
  have hb := congrArg (fun z : ℂ => ‖z‖) ha
  simp only [norm_mul, Circle.norm_coe, one_mul] at hb
  have hc : ‖2 * realProjection x - 2 * realProjection y‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => hne (mul_left_cancel₀ (by norm_num) e))
  rw [hb] at hc ⊢
  exact Real.log_mul (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hc)


private theorem circleLogDist_bound (p : 𝕋 × 𝕋) : circleLogDist p ≤ Real.log 2 := by
  unfold circleLogDist
  by_cases h : (p.1.toCircle : ℂ) - (p.2.toCircle : ℂ) = 0
  · rw [h, norm_zero, Real.log_zero]
    exact Real.log_nonneg (by norm_num)
  apply Real.log_le_log (norm_pos_iff.mpr h)
  exact (norm_sub_le _ _).trans (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)

private theorem circleLogDist_measurable :
    Measurable (circleLogDist (T := 2 * π)) := by
  have ht : Continuous (fun x : 𝕋 => (x.toCircle : ℂ)) :=
    continuous_induced_dom.comp continuous_toCircle
  exact Real.measurable_log.comp
    ((ht.comp continuous_fst).sub (ht.comp continuous_snd)).norm.measurable

/-- The lift has twice its logarithmic energy equal to the logarithmic energy
of the original measure in the variable 2Δ. -/
theorem lift_log_integral (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ z ∂ν, z.im = 0 ∧ ‖z‖ ≤ 1)
    (hd : ∀ᵐ p ∂ν.prod ν, p.1 ≠ p.2)
    (hi : Integrable (fun p : ℂ × ℂ => Real.log ‖2 * p.1 - 2 * p.2‖) (ν.prod ν)) :
    let μ := twoPointLift ν
    IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2) ∧
      Integrable circleLogDist (μ.prod μ) ∧
      (∫ p, Real.log ‖2 * p.1 - 2 * p.2‖ ∂ν.prod ν) =
        2 * ∫ p, circleLogDist p ∂μ.prod μ := by
  let μ := twoPointLift ν
  have hproj : MeasurePreserving realProjection μ ν := twoPointLift_projection ν hs
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have h := congrArg (fun m : Measure ℂ => m Set.univ) hproj.map_eq
    simpa only [Measure.map_apply hproj.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ] using h
  let F := fun p : ℂ × ℂ => Real.log ‖2 * p.1 - 2 * p.2‖
  let L := F ∘ Prod.map realProjection realProjection
  let r := Prod.map (id : 𝕋 → 𝕋) (fun x : 𝕋 => -x)
  have hp := hproj.prod hproj
  have hr : MeasurePreserving r (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod (twoPointLift_neg ν)
  have hne : ∀ᵐ p ∂μ.prod μ, realProjection p.1 ≠ realProjection p.2 :=
    hp.quasiMeasurePreserving.ae hd
  have hL : Integrable L (μ.prod μ) := hp.integrable_comp_of_integrable hi
  have hEq : L =ᵐ[μ.prod μ] (fun p => circleLogDist p + circleLogDist (r p)) :=
    hne.mono fun p h => projected_log_split _ _ h
  have hj : Integrable circleLogDist (μ.prod μ) := by
    refine ((integrable_const (Real.log 2)).add hL.norm).mono'
      circleLogDist_measurable.aestronglyMeasurable ?_
    filter_upwards [hEq] with p h
    change ‖circleLogDist p‖ ≤ Real.log 2 + ‖L p‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [circleLogDist_bound (r p), neg_le_abs (L p)]
    · exact (circleLogDist_bound p).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hk : Integrable (fun p => circleLogDist (r p)) (μ.prod μ) := hr.integrable_comp_of_integrable hj
  refine ⟨hprob, hne.mono fun p h e => h (congrArg realProjection e), hj, ?_⟩
  have hA : (∫ p, F p ∂ν.prod ν) = ∫ p, L p ∂μ.prod μ := by
    rw [← hp.map_eq]
    exact integral_map hp.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  have hB : (∫ p, circleLogDist (r p) ∂μ.prod μ) = ∫ p, circleLogDist p ∂μ.prod μ := by
    conv_rhs => rw [← hr.map_eq]
    exact (integral_map hr.aemeasurable (by rw [hr.map_eq]; exact hj.aestronglyMeasurable)).symm
  calc
    _ = ∫ p, L p ∂μ.prod μ := hA
    _ = ∫ p, circleLogDist p + circleLogDist (r p) ∂μ.prod μ := integral_congr_ae hEq
    _ = 2 * ∫ p, circleLogDist p ∂μ.prod μ := by
      rw [integral_add hj hk, hB]
      exact (two_mul _).symm

/-- Rigidity on the real interval using the circle logarithmic energy inequality. -/
theorem eq_arcsineLaw (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ z ∂ν, z.im = 0 ∧ ‖z‖ ≤ 1)
    (hd : ∀ᵐ p ∂ν.prod ν, p.1 ≠ p.2)
    (hi : Integrable (fun p : ℂ × ℂ => Real.log ‖2 * p.1 - 2 * p.2‖) (ν.prod ν))
    (he : 0 ≤ ∫ p, Real.log ‖2 * p.1 - 2 * p.2‖ ∂ν.prod ν) :
    ν = arcsineLaw := by
  obtain ⟨hprob, hdiag, hlog, hint⟩ := lift_log_integral ν hs hd hi
  have : IsProbabilityMeasure (twoPointLift ν) := hprob
  have h := circle_eq_haar (twoPointLift ν) hdiag hlog (by linarith)
  exact (twoPointLift_projection ν hs).map_eq.symm.trans
    (congrArg (Measure.map realProjection) h)

end XXZ.Arithmetic

