import Shuffle

/-! Disintegrating the ordered simplex at the last exchange.
Uses Mathlib's volume_preserving_piFinSuccAbove and Tonelli. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original.EventTimes

def simplex (k : ℕ) (T : ℝ) : Set (Times k) :=
  {t | (∀ i, t i ∈ Ioo 0 T) ∧ StrictMono t}

theorem simplex_measurable (k : ℕ) (T : ℝ) : MeasurableSet (simplex k T) := by
  have he : simplex k T = {t : Times k | (∀ i, t i ∈ Ioo 0 T) ∧
      ∀ i j, i < j → t i < t j} := by ext; simp [simplex,StrictMono]
  rw [he]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i =>
    measurable_pi_apply i measurableSet_Ioo) ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem snoc_mem {k : ℕ} {t : Times k} {s T : ℝ} :
    Fin.snoc t s ∈ simplex (k+1) T ↔ s ∈ Ioo 0 T ∧ t ∈ simplex k s := by
  constructor
  · rintro ⟨ht,hm⟩
    refine ⟨by simpa using ht (Fin.last k), fun i => ⟨?_,?_⟩,?_⟩
    · simpa using (ht i.castSucc).1
    · simpa using hm (Fin.castSucc_lt_last i)
    · intro i j h
      simpa using hm (Fin.castSucc_lt_castSucc_iff.mpr h)
  · rintro ⟨hs,ht,hm⟩
    constructor
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using hs
      | cast i => simpa using (show t i ∈ Ioo 0 T from ⟨(ht i).1, (ht i).2.trans hs.2⟩)
    · intro i j h
      cases i using Fin.lastCases with
      | last => exact ((Fin.le_last j).not_gt h).elim
      | cast i =>
        cases j using Fin.lastCases with
        | last => simpa using (ht i).2
        | cast j => simpa using hm (Fin.castSucc_lt_castSucc_iff.mp h)

theorem simplex_succ (k : ℕ) (T : ℝ) (f : Times (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t in simplex (k+1) T, f t) =
      ∫⁻ s in Ioo (0:ℝ) T, ∫⁻ t in simplex k s, f (Fin.snoc t s) := by
  let e : ℝ × Times k ≃ᵐ Times (k+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last k)).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last k)).symm
  have heq (s : ℝ) (t : Times k) : e (s,t) = Fin.snoc t s :=
    Fin.insertNth_last' s t
  rw [← lintegral_indicator (simplex_measurable _ _),
      ← he.lintegral_comp (hf.indicator (simplex_measurable _ _)), Measure.volume_eq_prod,
      lintegral_prod (fun a : ℝ × Times k => (simplex (k+1) T).indicator f (e a))
        (((hf.indicator (simplex_measurable _ T)).comp e.measurable).aemeasurable),
      ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioo 0 T
  · rw [indicator_of_mem hs, ← lintegral_indicator (simplex_measurable _ _)]
    exact lintegral_congr fun t => by simp [heq,indicator,snoc_mem,hs]
  · rw [indicator_of_notMem hs]
    simp [heq,indicator,snoc_mem,hs]

end XXZ.AnnalsGibbs.Original.EventTimes
