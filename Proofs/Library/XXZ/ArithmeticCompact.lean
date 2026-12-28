import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Step 60, §5. A common compact disk and exclusion of limits supported
on the real axis give a uniform lower bound outside a fixed strip. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace XXZ.Arithmetic

/-- The measures are all concentrated on one compact disk. In Prokhorov's
theorem we can therefore take the same compact set and zero error for every n. -/
private theorem disk_subsequence {μ : ℕ → ProbabilityMeasure ℂ} {R : ℝ}
    (hr : ∀ n, ∀ᵐ z ∂(μ n : Measure ℂ), ‖z‖ ≤ R) :
    ∃ ν : ProbabilityMeasure ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  let K := Metric.closedBall (0 : ℂ) R
  have hK := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ => K) (u := fun _ => (0 : ℝ≥0)) tendsto_const_nhds
    (fun _ => isCompact_closedBall _ _) (Or.inl inferInstance)
  have hmem (n : ℕ) : μ n ∈ {ρ : ProbabilityMeasure ℂ | ∀ _ : ℕ, ρ Kᶜ ≤ 0} := by
    intro _
    apply le_of_eq
    rw [ProbabilityMeasure.null_iff_toMeasure_null]
    have hae : ∀ᵐ z ∂(μ n : Measure ℂ), z ∈ K :=
      (hr n).mono (fun z hz => by simpa [K, Metric.mem_closedBall] using hz)
    exact ae_iff.mp hae
  obtain ⟨ν, _, φ, hφ, ht⟩ := hK.tendsto_subseq hmem
  exact ⟨ν, φ, hφ, ht⟩

/-- Apply the open-set inequality to a fixed strip width first. The widths
in the sequence eventually lie below this fixed width. -/
private theorem real_of_shrinking_strips {μ : ℕ → ProbabilityMeasure ℂ}
    {ν : ProbabilityMeasure ℂ} {δ : ℕ → ℝ} (hw : Tendsto μ atTop (𝓝 ν))
    (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hm : ∀ n, (μ n : Measure ℂ).real {z | δ n < |z.im|} < δ n) :
    ∀ᵐ z ∂(ν : Measure ℂ), z.im = 0 := by
  let G (m : ℕ) := {z : ℂ | δ m < |z.im|}
  have hzero (m : ℕ) : (ν : Measure ℂ) (G m) = 0 := by
    have ho : IsOpen (G m) := isOpen_lt continuous_const Complex.continuous_im.abs
    have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw ho
    have he : ∀ᶠ n in atTop, (μ n : Measure ℂ) (G m) ≤ ENNReal.ofReal (δ n) := by
      filter_upwards [ht.eventually (gt_mem_nhds (hp m))] with n hn
      have hsub : G m ⊆ G n := fun _ hz => lt_trans hn hz
      refine (measure_mono hsub).trans ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hm n).le
    have h := hl.trans (liminf_le_liminf he)
    rw [(ENNReal.tendsto_ofReal ht).liminf_eq, ENNReal.ofReal_zero] at h
    exact nonpos_iff_eq_zero.mp h
  have hall : ∀ᵐ z ∂(ν : Measure ℂ), ∀ m, |z.im| ≤ δ m := by
    refine ae_all_iff.mpr (fun m => ?_)
    rw [ae_iff]
    simpa only [not_le] using hzero m
  exact hall.mono (fun z hz => abs_nonpos_iff.mp (ge_of_tendsto' ht hz))

/-- If no subsequence escaping to infinity can have a weak limit concentrated
on the real axis, a fixed positive fraction stays outside a fixed strip. -/
theorem away_of_no_real {μ : ℕ → ProbabilityMeasure ℂ} {R : ℝ}
    (hr : ∀ n, ∀ᵐ z ∂(μ n : Measure ℂ), ‖z‖ ≤ R)
    (h : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ ν : ProbabilityMeasure ℂ,
      Tendsto (μ ∘ j) atTop (𝓝 ν) → (∀ᵐ z ∂(ν : Measure ℂ), z.im = 0) → False) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ n in atTop, c ≤ (μ n : Measure ℂ).real {z | ε < |z.im|} := by
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra hneg
  have hbad (k : ℕ) : ∃ n, k ≤ n ∧ (μ n : Measure ℂ).real {z | δ k < |z.im|} < δ k := by
    by_contra! hgood
    exact hneg ⟨δ k, δ k, hp k, hp k, eventually_atTop.2 ⟨k, hgood⟩⟩
  choose j hge hj using hbad
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hge tendsto_id
  obtain ⟨ν, φ, hφ, hw⟩ := disk_subsequence (μ := μ ∘ j) (fun k => hr (j k))
  apply h (j ∘ φ) (hjt.comp hφ.tendsto_atTop) ν hw
  exact real_of_shrinking_strips hw (fun k => hp (φ k)) (ht.comp hφ.tendsto_atTop)
    (fun k => hj (φ k))

end XXZ.Arithmetic
