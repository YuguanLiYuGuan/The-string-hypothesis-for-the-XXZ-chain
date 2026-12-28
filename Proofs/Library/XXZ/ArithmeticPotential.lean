import XXZ.ArithmeticFourierLaw
import XXZ.ArithmeticSpecial
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-! Logarithmic potentials of the arcsine law in the coordinate X = 2Δ. -/
noncomputable section
open MeasureTheory AddCircle
open scoped Real ENNReal
namespace XXZ.Arithmetic

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * π)

/-- For normalized Haar measure the logarithm of the chord length from a fixed
point on the circle is integrable and has mean zero. -/
private theorem chord_mean (a : 𝕋) :
    Integrable (fun y : 𝕋 => circleLogDist (y, a)) haarAddCircle ∧
      (∫ y : 𝕋, circleLogDist (y, a) ∂haarAddCircle) = 0 := by
  have hparam (t : ℝ) :
      circleLogDist ((t : 𝕋), a) = Real.log ‖circleMap 0 1 t - (a.toCircle : ℂ)‖ := by
    simp only [circleLogDist, AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne',
      one_mul, Circle.coe_exp, circleMap, Complex.ofReal_one, zero_add]
  constructor
  · have ht : Continuous (fun y : 𝕋 => (y.toCircle : ℂ)) :=
      continuous_induced_dom.comp continuous_toCircle
    have hm : Measurable (fun y : 𝕋 => circleLogDist (y, a)) :=
      Real.measurable_log.comp (ht.sub (continuous_const (y := (a.toCircle : ℂ)))).norm.measurable
    have hi : Integrable (fun y : 𝕋 => circleLogDist (y, a)) volume := by
      apply ((AddCircle.measurePreserving_mk (2 * π) 0).integrable_comp
        hm.aestronglyMeasurable).mp
      change Integrable (fun t : ℝ => circleLogDist ((t : 𝕋), a))
        (volume.restrict (Set.Ioc 0 (0 + 2 * π)))
      simp_rw [hparam, zero_add]
      exact (circleIntegrable_log_norm_sub_const (a := (a.toCircle : ℂ)) (c := 0) 1).1
    rw [AddCircle.volume_eq_smul_haarAddCircle] at hi
    exact (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr Real.two_pi_pos)
      ENNReal.ofReal_ne_top).mp hi
  · rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0]
    simp_rw [hparam, zero_add]
    exact circleAverage_log_norm_sub_const₁ (Circle.norm_coe a.toCircle)

private theorem arcsine_no_atom (x : ℝ) : ∀ᵐ z ∂arcsineLaw, z ≠ (x : ℂ) := by
  have h : ∀ᵐ y ∂arcsineLaw.map Complex.re, y ≠ x := by
    rw [arcsineLaw_density, ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)
  filter_upwards [ae_of_ae_map Complex.continuous_re.measurable.aemeasurable h] with z hz
  exact fun e => hz (by rw [e, Complex.ofReal_re])

theorem arcsine_ae_ne (x : ℝ) : ∀ᵐ z ∂arcsineLaw, 2 * (x : ℂ) - 2 * z ≠ 0 := by
  filter_upwards [arcsine_no_atom x] with z hz
  exact sub_ne_zero.mpr (fun e => hz (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e).symm)

/-- Project from the unit circle. At x = ±1 the two chords coincide,
so the same integral computation applies with the factor two. -/
theorem arcsine_potential_zero {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Integrable (fun z : ℂ => Real.log ‖2 * (x : ℂ) - 2 * z‖) arcsineLaw ∧
      (∫ z : ℂ, Real.log ‖2 * (x : ℂ) - 2 * z‖ ∂arcsineLaw) = 0 := by
  let a := upperLift (x : ℂ)
  have ha : realProjection a = (x : ℂ) := realProjection_upperLift _
    ⟨Complex.ofReal_im _, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx⟩
  let F := fun z : ℂ => Real.log ‖2 * (x : ℂ) - 2 * z‖
  have hm : Measurable F :=
    Real.measurable_log.comp (continuous_const.sub (continuous_const.mul continuous_id)).norm.measurable
  have hsplit : (F ∘ realProjection) =ᵐ[haarAddCircle]
      (fun y : 𝕋 => circleLogDist (y, a) + circleLogDist (y, -a)) := by
    filter_upwards [ae_of_ae_map continuous_realProjection.measurable.aemeasurable
      (arcsine_no_atom x)] with y hy
    change Real.log ‖2 * (x : ℂ) - 2 * realProjection y‖ = _
    rw [norm_sub_rev, ← ha]
    exact projected_log_split y a (by rwa [ha])
  obtain ⟨hia, hza⟩ := chord_mean a
  obtain ⟨hib, hzb⟩ := chord_mean (-a)
  have hi : Integrable F arcsineLaw :=
    (integrable_map_measure hm.aestronglyMeasurable
      continuous_realProjection.measurable.aemeasurable).mpr ((hia.add hib).congr hsplit.symm)
  refine ⟨hi, ?_⟩
  change (∫ z, F z ∂arcsineLaw) = 0
  rw [arcsineLaw, integral_map continuous_realProjection.measurable.aemeasurable
    hm.aestronglyMeasurable]
  exact (integral_congr_ae hsplit).trans
    ((integral_add hia hib).trans (by rw [hza, hzb, add_zero]))

/-- All roots of the monic Qₛ are in the interval in the Δ-coordinate.
Each contributes one integrable logarithm with zero integral. -/
theorem arcsine_test_zero {s : ℕ} (hs : 0 < s) :
    Integrable (fun z => Real.log (test (angleQ s) z)) arcsineLaw ∧
      (∫ z, Real.log (test (angleQ s) z) ∂arcsineLaw) = 0 := by
  let x := fun k : ℕ => Real.cos (k * π / s)
  let F := fun (k : ℕ) (z : ℂ) => Real.log ‖2 * z - 2 * (x k : ℂ)‖
  have hmean (k : ℕ) : Integrable (F k) arcsineLaw ∧ (∫ z, F k z ∂arcsineLaw) = 0 := by
    have hx : x k ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have h := arcsine_potential_zero hx
    simp_rw [norm_sub_rev (2 * (x k : ℂ))] at h
    exact h
  have hsum : (fun z => Real.log (test (angleQ s) z)) =ᵐ[arcsineLaw]
      (fun z => ∑ k ∈ Finset.Ico 1 s, F k z) := by
    have hall : ∀ᵐ z ∂arcsineLaw, ∀ k, 2 * (x k : ℂ) - 2 * z ≠ 0 :=
      ae_all_iff.mpr (fun k => arcsine_ae_ne (x k))
    have hm : (polyC (angleQ s)).Monic := (angleQ_monic hs).map _
    filter_upwards [hall] with z hz
    rw [test, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hm, roots_angleQ hs,
      Multiset.map_map]
    have hn : (0 : ℂ) ∉ (Finset.Ico 1 s).val.map (fun k => 2*z - 2 * (x k : ℂ)) := by
      intro h
      obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp h
      exact hz k (sub_eq_zero.mpr (sub_eq_zero.mp hk).symm)
    have he := log_norm_multiset_prod hn
    rw [Multiset.map_map] at he
    exact he
  have hi (k : ℕ) (_ : k ∈ Finset.Ico 1 s) : Integrable (F k) arcsineLaw := (hmean k).1
  refine ⟨(integrable_finsetSum _ hi).congr hsum.symm, ?_⟩
  rw [integral_congr_ae hsum, integral_finsetSum _ hi]
  exact Finset.sum_eq_zero (fun k _ => (hmean k).2)

end XXZ.Arithmetic
