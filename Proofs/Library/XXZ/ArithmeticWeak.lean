import XXZ.ArithmeticMeasure
import XXZ.ArithmeticLog
import Mathlib.Tactic.FieldSimp

/-! Sections 4 and 5 use bounded continuous tests before taking weak limits. -/
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace XXZ.Arithmetic


variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

def test (Q : ℤ[X]) (z : ℂ) := ‖(polyC Q).eval (2*z)‖

theorem continuous_test (Q : ℤ[X]) : Continuous (test Q) :=
  ((polyC Q).continuous.comp (continuous_const.mul continuous_id)).norm

def cutLog {α : Type*} [TopologicalSpace α] (f : α → ℝ) (hf : Continuous f)
    {a C : ℝ} (ha : 0 < a) (h : a ≤ C) : α →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => Real.log (max a (min C (f z))),
      (continuous_const.max (continuous_const.min hf)).log
        (fun _ => ne_of_gt (lt_of_lt_of_le ha (le_max_left _ _)))⟩
    (Real.log C - Real.log a) (by
      have lo (x : α) : Real.log a ≤ Real.log (max a (min C (f x))) :=
        Real.log_le_log ha (le_max_left ..)
      have hi (x : α) : Real.log (max a (min C (f x))) ≤ Real.log C :=
        Real.log_le_log (lt_of_lt_of_le ha (le_max_left _ _)) (max_le h (min_le_left ..))
      intro x y
      rw [Real.dist_eq, abs_le]
      change _ ≤ Real.log (max a (min C (f x))) - Real.log (max a (min C (f y))) ∧
        Real.log (max a (min C (f x))) - Real.log (max a (min C (f y))) ≤ _
      constructor <;> linarith [lo x, hi x, lo y, hi y])

theorem cutLog_eq {α : Type*} [TopologicalSpace α] {f : α → ℝ} {hf : Continuous f}
    {a C : ℝ} {ha : 0 < a} {h : a ≤ C} {z : α} (hz : f z ≤ C) :
    cutLog f hf ha h z = Real.log (max a (f z)) := by
  change Real.log (max a (min C (f z))) = _
  rw [min_eq_right hz]

/-- Weak limits of the root measures satisfy the logarithmic test for
any fixed integer polynomial having no common complex root with the sequence. -/
theorem RootLimit.log_test (d : RootLimit P μ) (Q : ℤ[X])
    (hQ : ∀ n, ∀ z ∈ (polyC (P n)).roots, (polyC Q).eval z ≠ 0) :
    (∀ᵐ z ∂(μ : Measure ℂ), test Q z ≠ 0) ∧
    Integrable (fun z => Real.log (test Q z)) (μ : Measure ℂ) ∧
    0 ≤ ∫ z, Real.log (test Q z) ∂(μ : Measure ℂ) := by
  obtain ⟨C,hC,hu,hu'⟩ := d.bounded (test Q) (continuous_test Q)
  apply log_of_truncated _ _ (continuous_test Q) (fun _ => norm_nonneg _) C hC hu'
  intro a ha ha'
  let F := cutLog (test Q) (continuous_test Q) ha (ha'.le.trans hC)
  have hlim := d.integrals F
  have he : (∫ z, F z ∂(μ : Measure ℂ)) =
      ∫ z, Real.log (max a (test Q z)) ∂(μ : Measure ℂ) :=
    integral_congr_ae (hu'.mono (fun _ hz => cutLog_eq hz))
  rw [← he]
  have hl := d.small.const_mul (-(Q.natDegree : ℝ))
  rw [mul_zero] at hl
  apply le_of_tendsto_of_tendsto hl hlim
  apply Eventually.of_forall
  intro n
  have hp : P n ≠ 0 := fun e => by simpa [e] using d.positive n
  change _ * rate (P n) ≤ _ / _
  rw [rate, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((log_resultant_lower (P n) Q hp (hQ n)).trans ?_)
    (Nat.cast_nonneg _)
  apply Multiset.sum_map_le_sum_map
  intro z hz
  unfold F
  rw [cutLog_eq (hu n z hz), test, mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  exact Real.log_le_log (norm_pos_iff.mpr (hQ n z hz)) (le_max_right ..)

theorem RootLimit.log_real_test (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (Q : ℤ[X]) (hQ : ∀ z, (polyC Q).eval z = 0 → z.im = 0) :
    (∀ᵐ z ∂(μ : Measure ℂ), test Q z ≠ 0) ∧
    Integrable (fun z => Real.log (test Q z)) (μ : Measure ℂ) ∧
    0 ≤ ∫ z, Real.log (test Q z) ∂(μ : Measure ℂ) :=
  d.log_test Q (fun n z hz e => hr n z hz (hQ z e))

/-- The mass estimate uses only the upper bound at the limit itself. -/
theorem mass_bound (μ : Measure ℂ) [IsProbabilityMeasure μ] (f : ℂ → ℝ) (hf : Continuous f)
    (h : (∀ᵐ z ∂μ, f z ≠ 0) ∧ Integrable (fun z => Real.log (f z)) μ ∧
      0 ≤ ∫ z, Real.log (f z) ∂μ) (hn : ∀ z, 0 ≤ f z)
    {a C : ℝ} (ha : 0 < a) (ha' : a < 1) (hC : 1 ≤ C) (hu : ∀ᵐ z ∂μ, f z ≤ C) :
    Real.log (1/a) / Real.log (C/a) ≤ μ.real {z | a < f z} := by
  have hp : 0 < C := by linarith
  have hd := Real.log_pos ((one_lt_div ha).mpr (ha'.trans_le hC))
  let E := {z | a < f z}
  have he : MeasurableSet E := (isOpen_lt continuous_const hf).measurableSet
  have hi : Integrable (E.indicator (fun _ => Real.log (C/a))) μ :=
    (integrable_const _).indicator he
  have hle : (fun z => Real.log (f z)) ≤ᵐ[μ]
      (fun z => Real.log a + E.indicator (fun _ => Real.log (C/a)) z) := by
    filter_upwards [h.1, hu] with z hz hz'
    have hfz := lt_of_le_of_ne (hn z) (Ne.symm hz)
    by_cases hE : z ∈ E
    · rw [Set.indicator_of_mem hE, Real.log_div hp.ne' ha.ne']
      linarith [Real.log_le_log hfz hz']
    · rw [Set.indicator_of_notMem hE, add_zero]
      exact Real.log_le_log hfz (le_of_not_gt hE)
  have ub := h.2.2.trans (integral_mono_ae h.2.1 ((integrable_const _).add hi) hle)
  simp only [Pi.add_apply] at ub
  rw [integral_add (integrable_const (Real.log a)) hi, integral_const, integral_indicator_const _ he,
      probReal_univ, one_smul, smul_eq_mul] at ub
  rw [div_le_iff₀ hd, Real.log_div one_ne_zero ha.ne', Real.log_one]
  change _ ≤ μ.real E * _
  linarith

end XXZ.Arithmetic

