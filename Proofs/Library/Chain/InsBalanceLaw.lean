import InsPath
import BondBoxes
import InsBox

/-! Restricting the bond law to zero net current recovers the balanced
record measure, including the empty record. For the product identity
we use Measure.restrict_pi_pi from leanprover-community/mathlib4,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0). -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord

theorem through_one (B : UnrestrictedRecord) : through B.events 1 = total B.events := by
  have h : B.events.filter (fun e => decide (e.1 ≤ 1)) = B.events :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (B.times e he).2.le
  rw [through, h]

theorem total_measurable : Measurable fun B : UnrestrictedRecord => total B.events := by
  simp_rw [← through_one]
  exact measurable_through.comp (measurable_id.prodMk measurable_const)

theorem measurable_balance :
    MeasurableSet {B : UnrestrictedRecord | total B.events = 0} :=
  measurableSet_eq_fun total_measurable measurable_const

/-- Both laws assign Lebesgue measure to the same ordered times for a
fixed choice of signs. The balanced simplex adds precisely the test on
the total current. -/
theorem law_restrict_balance :
    law.restrict {B : UnrestrictedRecord | total B.events = 0} =
      pathMeasure.map ofBalanced := by
  ext A hA
  have hU := hA.inter measurable_balance
  have hB := measurable_ofBalanced hA
  rw [Measure.restrict_apply hA, law_apply _ hU, Measure.map_apply measurable_ofBalanced hA,
    Batch.path_apply _ hB]
  refine tsum_congr fun n => tsum_congr fun σ => ?_
  rw [part, Batch.part, Measure.map_apply (packOne_measurable σ) hU,
    Measure.map_apply (Batch.packOne_measurable σ) hB,
    Measure.restrict_apply (packOne_measurable σ hU),
    Measure.restrict_apply (Batch.packOne_measurable σ hB)]
  apply congrArg (volume : Measure (Fin n → ℝ))
  ext t
  change ((packOne σ t ∈ A ∧ total (packOne σ t).events = 0) ∧ t ∈ region n) ↔
    (ofBalanced (Batch.packOne σ t) ∈ A ∧ t ∈ simplex σ)
  constructor
  · rintro ⟨⟨hm, hz⟩, ht⟩
    rw [packOne, dite_eq_left ht] at hm hz
    have hs : t ∈ simplex σ := ⟨fun {_ _} hij => ht.2 _ _ hij, ht.1, hz⟩
    refine ⟨?_, hs⟩
    rw [Batch.packOne, dite_eq_left hs]
    exact hm
  · rintro ⟨hm, hs⟩
    have ht : t ∈ region n := ⟨hs.2.1, fun _ _ hij => hs.1 hij⟩
    rw [Batch.packOne, dite_eq_left hs] at hm
    rw [packOne, dite_eq_left ht]
    exact ⟨⟨hm, hs.2.2⟩, ht⟩

variable {ι : Type*} [Fintype ι]

theorem measurable_balance_on (E : Set ι) :
    MeasurableSet {B : ι → UnrestrictedRecord | ∀ i ∈ E, total (B i).events = 0} :=
  MeasurableSet.pi (Set.to_countable E) (fun _ _ => measurable_balance)

/-- E is the set of exterior bonds. No restriction is imposed on its
complement. The measure on each exterior bond is not normalized. -/
theorem pi_restrict_balance (E : Set ι) [DecidablePred (· ∈ E)] :
    (Measure.pi (fun _ : ι => law)).restrict
      {B : ι → UnrestrictedRecord | ∀ i ∈ E, total (B i).events = 0} =
      Measure.pi (fun i : ι => if i ∈ E then pathMeasure.map ofBalanced else law) := by
  let U (i : ι) : Set UnrestrictedRecord :=
    if i ∈ E then {B | total B.events = 0} else univ
  have hset : {B : ι → UnrestrictedRecord | ∀ i ∈ E, total (B i).events = 0} = univ.pi U := by
    ext B
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
    exact forall_congr' fun i => by by_cases h : i ∈ E <;> simp [U, h]
  rw [hset, Measure.restrict_pi_pi]
  congr 1
  funext i
  by_cases hi : i ∈ E <;> simp [hi, law_restrict_balance]

/-- For an integrand supported on balanced exterior records, the
restriction can be made separately in each exterior factor. -/
theorem lintegral_pi_balance (E : Set ι) [DecidablePred (· ∈ E)]
    (f : (ι → UnrestrictedRecord) → ℝ≥0∞)
    (hf : ∀ B, f B ≠ 0 → ∀ i ∈ E, total (B i).events = 0) :
    (∫⁻ B, f B ∂Measure.pi (fun _ : ι => law)) =
      ∫⁻ B, f B ∂Measure.pi (fun i : ι => if i ∈ E then pathMeasure.map ofBalanced else law) := by
  rw [← pi_restrict_balance E, ← lintegral_indicator (measurable_balance_on E)]
  congr 1
  funext B
  by_cases h : f B = 0
  · simp [Set.indicator, h]
  · exact (indicator_of_mem (hf B h) _).symm

/-- The same restriction applies to signed or complex amplitudes. -/
theorem integral_pi_balance {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Set ι) [DecidablePred (· ∈ E)] (f : (ι → UnrestrictedRecord) → V)
    (hf : ∀ B, f B ≠ 0 → ∀ i ∈ E, total (B i).events = 0) :
    (∫ B, f B ∂Measure.pi (fun _ : ι => law)) =
      ∫ B, f B ∂Measure.pi (fun i : ι => if i ∈ E then pathMeasure.map ofBalanced else law) := by
  rw [← pi_restrict_balance E]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun B h => Classical.byContradiction fun hn => h (hf B hn))).symm

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
