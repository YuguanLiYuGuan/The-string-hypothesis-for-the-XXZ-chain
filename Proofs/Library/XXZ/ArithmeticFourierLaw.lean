import XXZ.ArithmeticLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
noncomputable section
open MeasureTheory AddCircle
open scoped Real ENNReal
namespace XXZ.Arithmetic

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * π)

private theorem realProjection_coe_re (θ : ℝ) :
    (realProjection (θ : 𝕋)).re = Real.cos θ := by
  simp only [realProjection, Complex.ofReal_re, AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- On the fundamental interval, the cap where the real coordinate exceeds
x is the open interval with endpoints ± arccos x. -/
private theorem cap_preimage {x : ℝ} (hx : -1 ≤ x) :
    (QuotientAddGroup.mk : ℝ → 𝕋) ⁻¹' {u : 𝕋 | x < (realProjection u).re} ∩
      Set.Ioc (-π) (-π + 2 * π) = Set.Ioo (-Real.arccos x) (Real.arccos x) := by
  rw [show -π + 2 * π = π by ring]
  ext θ
  change (x < (realProjection (θ : 𝕋)).re ∧ -π < θ ∧ θ ≤ π) ↔
    -Real.arccos x < θ ∧ θ < Real.arccos x
  rw [realProjection_coe_re, ← abs_lt]
  constructor
  · rintro ⟨h, h₁, h₂⟩
    have hθ : |θ| ≤ π := abs_le.mpr ⟨h₁.le, h₂⟩
    have hc := Real.arccos_lt_arccos hx h (Real.cos_le_one _)
    rwa [← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hθ] at hc
  · intro h
    have hθ := h.trans_le (Real.arccos_le_pi x)
    refine ⟨?_, (abs_lt.mp hθ).1, (abs_lt.mp hθ).2.le⟩
    by_contra! hn
    have hc := Real.arccos_le_arccos hn
    rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hθ.le] at hc
    exact h.not_ge hc

private theorem haar_cap {x : ℝ} (hx : -1 ≤ x) :
    (haarAddCircle (T := 2 * π)).real {u : 𝕋 | x < (realProjection u).re} =
      Real.arccos x / π := by
  have hs : MeasurableSet {u : 𝕋 | x < (realProjection u).re} :=
    measurableSet_lt measurable_const
      (Complex.continuous_re.comp continuous_realProjection).measurable
  have he := AddCircle.add_projection_respects_measure (2 * π) (-π) hs
  rw [cap_preimage hx, Real.volume_Ioo, AddCircle.volume_eq_smul_haarAddCircle,
    smul_apply, smul_eq_mul] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (by linarith [Real.arccos_nonneg x])] at hr
  rw [measureReal_def, eq_div_iff Real.pi_pos.ne']
  linarith

/-- The distribution function of the real coordinate of the projected measure,
including both endpoints and the two complementary half-lines. -/
theorem arcsineLaw_cdf (x : ℝ) :
    (arcsineLaw.map Complex.re).real (Set.Iic x) = 1 / 2 + Real.arcsin x / π := by
  rw [measureReal_def, Measure.map_apply Complex.continuous_re.measurable measurableSet_Iic,
    arcsineLaw, Measure.map_apply continuous_realProjection.measurable
      (Complex.continuous_re.measurable measurableSet_Iic)]
  change (haarAddCircle (T := 2 * π)).real {u : 𝕋 | (realProjection u).re ≤ x} = _
  by_cases hx : -1 ≤ x
  · have hs : MeasurableSet {u : 𝕋 | x < (realProjection u).re} :=
      measurableSet_lt measurable_const
        (Complex.continuous_re.comp continuous_realProjection).measurable
    have hc : {u : 𝕋 | (realProjection u).re ≤ x} =
        {u : 𝕋 | x < (realProjection u).re}ᶜ := by ext; simp
    rw [hc, probReal_compl_eq_one_sub hs, haar_cap hx, Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp
    ring
  · have he : {u : 𝕋 | (realProjection u).re ≤ x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hr := Complex.abs_re_le_norm (u.toCircle : ℂ)
      rw [Circle.norm_coe] at hr
      apply hx
      simp only [Set.mem_ofPred_eq, realProjection, Complex.ofReal_re] at hu
      exact (abs_le.mp hr).1.trans hu
    rw [he, measureReal_empty, Real.arcsin_of_le_neg_one (not_le.mp hx).le]
    field_simp
    ring

/-- In the open interval, the derivative of the distribution function is
the density given in the paper. -/
theorem arcsineLaw_cdf_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => (arcsineLaw.map Complex.re).real (Set.Iic t))
      (1 / (π * √(1 - x ^ 2))) x := by
  simp_rw [arcsineLaw_cdf]
  have hd := ((Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).div_const π).const_add (1/2)
  simpa only [div_div, mul_comm] using hd

private theorem volume_image_sdiff_finite (f : ℝ → ℝ) (s : Set ℝ) (e : Set ℝ) (he : e.Finite) :
    volume (f '' (s \ e)) = volume (f '' s) := by
  refine le_antisymm (measure_mono (Set.image_mono Set.sdiff_subset)) ?_
  rw [← measure_sdiff_null (s := f '' s) ((he.image f).measure_zero volume)]
  apply measure_mono
  rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
  exact ⟨x, ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩

/-- Projecting uniform angular measure to the real diameter gives the
arcsine density on (-1,1), with zero mass at the endpoints and outside.
With the real square root and division of Lean the formula is already
zero whenever x² ≥ 1. -/
theorem arcsineLaw_density :
    arcsineLaw.map Complex.re =
      volume.withDensity (fun x : ℝ => ENNReal.ofReal (1 / (π * √(1 - x ^ 2)))) := by
  let f : ℝ → ℝ := fun x => 1 / 2 + Real.arcsin x / π
  let d : ℝ → ℝ := fun x => 1 / (π * √(1 - x ^ 2))
  let e : Set ℝ := {-1, 1}
  have he : e.Finite := by simp [e]
  have hm : Monotone f := fun _ _ h => add_le_add_right
    (div_le_div_of_nonneg_right (Real.arcsin_le_arcsin h) Real.pi_pos.le) _
  have hc : Continuous f := continuous_const.add (Real.continuous_arcsin.div_const _)
  have hf : ∀ x ≤ -1, f x = 0 := by
    intro x h
    simp only [f, Real.arcsin_of_le_neg_one h]
    field_simp
    ring
  have : IsFiniteMeasure arcsineLaw := by unfold arcsineLaw; infer_instance
  apply Measure.ext_of_Iic
  intro a
  have hlow := min_le_left (-1 : ℝ) a
  have hupp := min_le_right (-1 : ℝ) a
  have hi : f '' Set.Iic a = Set.Icc 0 (f a) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hf _ (min_le_left (-1) x)) ▸ hm (min_le_right (-1) x), hm hx⟩
    · rw [← hf _ hlow]
      exact (intermediate_value_Icc hupp hc.continuousOn).trans
        (Set.image_mono Set.Icc_subset_Iic_self)
  have hd : ∀ x ∈ Set.Iic a \ e, HasDerivWithinAt f (d x) (Set.Iic a \ e) x := by
    intro x hx
    have h₁ : x ≠ -1 := fun h => hx.2 (by simp [e, h])
    have h₂ : x ≠ 1 := fun h => hx.2 (by simp [e, h])
    have ha := ((Real.hasDerivAt_arcsin h₁ h₂).div_const π).const_add (1/2)
    apply HasDerivAt.hasDerivWithinAt
    simpa only [d, f, div_div, mul_comm] using ha
  have hz : volume.withDensity (fun x => ENNReal.ofReal (d x)) e = 0 :=
    withDensity_absolutelyContinuous _ _ (he.measure_zero volume)
  change (arcsineLaw.map Complex.re) (Set.Iic a) =
    volume.withDensity (fun x => ENNReal.ofReal (d x)) (Set.Iic a)
  rw [← measure_sdiff_null (s := Set.Iic a) hz,
    withDensity_apply _ (measurableSet_Iic.diff he.measurableSet),
    lintegral_deriv_eq_volume_image_of_monotoneOn
      (measurableSet_Iic.diff he.measurableSet) hd (hm.monotoneOn _),
    volume_image_sdiff_finite f _ _ he, hi, Real.volume_Icc, sub_zero]
  change _ = ENNReal.ofReal (1 / 2 + Real.arcsin a / π)
  rw [← arcsineLaw_cdf, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end XXZ.Arithmetic
