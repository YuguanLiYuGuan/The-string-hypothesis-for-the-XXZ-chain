import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Removing the lower cutoff in the logarithmic integral (§4).
Since Real.log 0 is defined to be zero, nonvanishing almost everywhere and
integrability must both be established before using the ordinary real integral. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XXZ.Arithmetic

/-- A uniform lower bound of zero for all truncated logarithmic integrals
excludes mass at the zero set and gives a finite nonnegative log integral. -/
theorem log_of_truncated {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (C : ℝ) (hC : 1 ≤ C) (hu : ∀ᵐ z ∂μ, f z ≤ C)
    (h : ∀ a : ℝ, 0 < a → a < 1 → 0 ≤ ∫ z, Real.log (max a (f z)) ∂μ) :
    (∀ᵐ z ∂μ, f z ≠ 0) ∧ Integrable (fun z => Real.log (f z)) μ ∧
      0 ≤ ∫ z, Real.log (f z) ∂μ := by
  let a (n : ℕ) := Real.exp (-(n : ℝ) - 1)
  let F (n : ℕ) (z : α) := Real.log (max (a n) (f z))
  let U (n : ℕ) (z : α) := ENNReal.ofReal (Real.log C - F n z)
  have hpos (n : ℕ) : 0 < a n := Real.exp_pos _
  have hsmall (n : ℕ) : a n < 1 := by
    unfold a
    apply Real.exp_lt_one_iff.mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : 0 ≤ Real.log C := Real.log_nonneg hC
  have hF (n : ℕ) : Continuous (F n) :=
    (continuous_const.max hf).log fun z => (lt_max_of_lt_left (hpos n)).ne'
  have hupper (n : ℕ) : ∀ᵐ z ∂μ, F n z ≤ Real.log C := by
    filter_upwards [hu] with z hz
    exact Real.log_le_log (lt_max_of_lt_left (hpos n)) (max_le ((hsmall n).le.trans hC) hz)
  have hInt (n : ℕ) : Integrable (F n) μ := by
    refine (integrable_const ((n : ℝ) + 1 + Real.log C)).mono'
      (hF n).aestronglyMeasurable ?_
    filter_upwards [hupper n] with z hz
    have hlow : -(n : ℝ) - 1 ≤ F n z := by
      calc
        _ = Real.log (a n) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (hpos n) (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have hUm (n : ℕ) : Measurable (U n) :=
    (measurable_const.sub (hF n).measurable).ennreal_ofReal
  have hmono : Monotone U := by
    intro i j hij z
    have ha : a j ≤ a i := by
      unfold a
      apply Real.exp_le_exp.mpr
      linarith [show (i : ℝ) ≤ j by exact_mod_cast hij]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
      (Real.log_le_log (lt_max_of_lt_left (hpos j)) (max_le_max ha (le_refl (f z)))) _)
  -- The nonnegative deficits have uniformly bounded integrals.
  have hsup : ∫⁻ z, ⨆ n, U n z ∂μ ≤ ENNReal.ofReal (Real.log C) := by
    rw [lintegral_iSup hUm hmono]
    apply iSup_le
    intro n
    have hi : Integrable (fun z => Real.log C - F n z) μ :=
      (integrable_const _).sub (hInt n)
    have hnon : 0 ≤ᵐ[μ] (fun z => Real.log C - F n z) :=
      (hupper n).mono fun _ hle => sub_nonneg.mpr hle
    unfold U
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnon]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub (integrable_const _) (hInt n), integral_const]
    simpa [Measure.real] using
      (sub_le_self (Real.log C) (show 0 ≤ ∫ z, F n z ∂μ from h _ (hpos n) (hsmall n)))
  -- At any zero the same deficits would diverge to infinity.
  have hnz : ∀ᵐ z ∂μ, f z ≠ 0 := by
    filter_upwards [ae_lt_top (Measurable.iSup hUm)
      (hsup.trans_lt ENNReal.ofReal_lt_top).ne] with z hz
    intro hzero
    obtain ⟨n, hn'⟩ := exists_nat_gt (⨆ i, U i z).toReal
    have hterm := (ENNReal.ofReal_le_iff_le_toReal hz.ne).mp
      (show ENNReal.ofReal (Real.log C - F n z) ≤ ⨆ i, U i z from le_iSup (fun i => U i z) n)
    rw [show F n z = -(n : ℝ) - 1 by
      simp only [F, hzero, max_eq_left (hpos n).le, a, Real.log_exp]] at hterm
    linarith
  -- Away from zero some cutoff is already below f, pointwise.
  let G (z : α) := Real.log C - Real.log (f z)
  have hG : ∫⁻ z, ENNReal.ofReal (G z) ∂μ ≤ ENNReal.ofReal (Real.log C) := by
    refine le_trans (lintegral_mono_ae ?_) hsup
    filter_upwards [hnz] with z hz
    have hp := (hn z).lt_of_ne hz.symm
    obtain ⟨n, hn'⟩ := exists_nat_gt (-Real.log (f z))
    have hle : a n ≤ f z := by
      calc
        _ ≤ Real.exp (Real.log (f z)) := Real.exp_le_exp.mpr (by linarith)
        _ = f z := Real.exp_log hp
    refine le_trans (le_of_eq ?_) (le_iSup (fun i => U i z) n)
    simp only [U, F, max_eq_right hle, G]
  have hnn : 0 ≤ᵐ[μ] G := by
    filter_upwards [hu, hnz] with z hz hz'
    exact sub_nonneg.mpr (Real.log_le_log ((hn z).lt_of_ne hz'.symm) hz)
  have hGi : Integrable G μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (measurable_const.sub (Real.measurable_log.comp hf.measurable)).aestronglyMeasurable hnn).mp
    exact (hG.trans_lt ENNReal.ofReal_lt_top).ne
  have hi : Integrable (fun z => Real.log (f z)) μ := by
    simpa [G, Pi.sub_def] using (integrable_const (Real.log C)).sub hGi
  refine ⟨hnz, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hGi hnn, ENNReal.ofReal_le_ofReal_iff hc] at hG
  unfold G at hG
  rw [integral_sub (integrable_const _) hi, integral_const] at hG
  simpa [Measure.real] using hG

end XXZ.Arithmetic


