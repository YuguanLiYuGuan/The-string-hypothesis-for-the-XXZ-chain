import Path

/-! Common event times have measure zero, thermal/03_gibbs.tex, line 44.

A record of length zero has positive mass. The coordinate test below always
checks the length before reading a time. The final statements quantify over
members of the actual event lists, so no padded value enters the comparison.

We use Measure.pi_hyperplane and measurePreserving_piEquivPiSubtypeProd
from leanprover-community/mathlib4, fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0). -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

/-- Restricting Lebesgue measure to an ordered simplex preserves the
nullity of the hyperplane where one specified coordinate is fixed. -/
theorem ae_simplex_time_ne {n : ℕ} (σ : Fin n → Bool) (i : Fin n) (t : ℝ) :
    ∀ᵐ s ∂(volume.comap (Subtype.val : simplex σ → Fin n → ℝ)), s.val i ≠ t := by
  rw [ae_iff, (MeasurableEmbedding.subtype_coe (measurable_simplex σ)).comap_apply]
  refine measure_mono_null ?_
    (Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i t)
  rintro _ ⟨s, hs, rfl⟩
  exact not_not.mp hs

theorem event_fromTimes {n : ℕ} (σ : Fin n → Bool) (s : simplex σ) (i : ℕ) (hi : i < n) :
    event (fromTimes σ s) i = (s.val ⟨i,hi⟩, σ ⟨i,hi⟩) := by
  simp [event, recordCode, fromTimes, hi]

theorem ae_event_time_ne (i : ℕ) (t : ℝ) :
    ∀ᵐ B ∂pathMeasure, i < B.events.length → (event B i).1 ≠ t := by
  have hm : MeasurableSet {B : Record | i < B.events.length → (event B i).1 ≠ t} := by
    apply MeasurableSet.imp (measurableSet_lt measurable_const length_measurable)
    exact (measurableSet_eq_fun (event_measurable i).fst measurable_const).compl
  rw [pathMeasure, ae_add_measure_iff]
  refine ⟨(ae_dirac_iff hm).mpr (by simp [empty]), Measure.ae_sum_iff.mpr fun n =>
    Measure.ae_sum_iff.mpr fun σ => ?_⟩
  rw [ae_map_iff (measurable_times σ).aemeasurable hm]
  by_cases hi : i < n+1
  · filter_upwards [ae_simplex_time_ne σ ⟨i,hi⟩ t] with s hs
    intro _
    rw [event_fromTimes σ s i hi]
    exact hs
  · exact .of_forall fun s h => (hi (by simpa [fromTimes] using h)).elim

theorem ae_no_ties_indices :
    ∀ᵐ p ∂pathMeasure.prod pathMeasure, ∀ i j : ℕ,
      i < p.1.events.length → j < p.2.events.length →
      (event p.1 i).1 ≠ (event p.2 j).1 := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have hl (k : ℕ) : MeasurableSet {B : Record | k < B.events.length} :=
    measurableSet_lt measurable_const length_measurable
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · apply MeasurableSet.imp (measurable_fst (hl i))
    apply MeasurableSet.imp (measurable_snd (hl j))
    exact (measurableSet_eq_fun ((event_measurable i).fst.comp measurable_fst)
      ((event_measurable j).fst.comp measurable_snd)).compl
  · exact .of_forall fun B =>
      (ae_event_time_ne j (event B i).1).mono fun _ h _ hj => (h hj).symm

theorem ae_no_ties :
    ∀ᵐ p ∂pathMeasure.prod pathMeasure,
      ∀ e ∈ p.1.events, ∀ f ∈ p.2.events, e.1 ≠ f.1 := by
  filter_upwards [ae_no_ties_indices] with p hp
  intro e he f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  simpa [event, recordCode, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    using hp i j hi hj

theorem measure_ties_zero :
    (pathMeasure.prod pathMeasure)
      {p | ∃ e ∈ p.1.events, ∃ f ∈ p.2.events, e.1 = f.1} = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp ae_no_ties)
  rintro p ⟨e,he,f,hf,ht⟩
  exact fun h => h e he f hf ht

private theorem pair_of_split {ι : Type*} {κ : Type*} {δ : Type*} {α : Type*}
    [Fintype ι] [Fintype κ] [Fintype δ] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {f : (ι → α) → (κ → α) × (δ → α)}
    (hs : MeasurePreserving f (Measure.pi (fun _ : ι => μ))
      ((Measure.pi (fun _ : κ => μ)).prod (Measure.pi (fun _ : δ => μ))))
    (i : κ) (j : δ) :
    QuasiMeasurePreserving (fun B => ((f B).1 i, (f B).2 j))
      (Measure.pi (fun _ : ι => μ)) (μ.prod μ) := by
  have hi := Measure.quasiMeasurePreserving_eval (fun _ : κ => μ) i
  have hj := Measure.quasiMeasurePreserving_eval (fun _ : δ => μ) j
  exact (hi.prodMap hj).comp hs.quasiMeasurePreserving

private theorem pi_pair_projection_of_pred {ι : Type*} {α : Type*} [Fintype ι]
    [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (p : ι → Prop)
    [DecidablePred p] (i j : ι) (hi : p i) (hj : ¬p j) :
    QuasiMeasurePreserving (fun B : ι → α => (B i, B j))
      (Measure.pi (fun _ : ι => μ)) (μ.prod μ) := by
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  exact pair_of_split μ hs ⟨i, hi⟩ ⟨j, hj⟩

/-- Split off one record, then evaluate a distinct coordinate of the
remaining family. No probability normalization of μ is needed. -/
theorem pi_pair_projection {ι : Type*} {α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (i j : ι) (h : i ≠ j) :
    QuasiMeasurePreserving (fun B : ι → α => (B i, B j))
      (Measure.pi (fun _ : ι => μ)) (μ.prod μ) := by
  exact pi_pair_projection_of_pred μ (fun a => a = i) i j rfl (Ne.symm h)

theorem ae_no_ties_pi {ι : Type*} [Fintype ι] :
    ∀ᵐ B ∂Measure.pi (fun _ : ι => pathMeasure),
      ∀ i j, i ≠ j → ∀ e ∈ (B i).events, ∀ f ∈ (B j).events, e.1 ≠ f.1 := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : i = j
  · exact .of_forall fun _ hij => (hij h).elim
  · exact ((pi_pair_projection pathMeasure i j h).ae ae_no_ties).mono fun _ hB _ => hB

end XXZ.AnnalsGibbs.Original
