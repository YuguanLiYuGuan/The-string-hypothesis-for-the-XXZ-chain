import InsAnswers
import InsWeight

/-! The last record and occupation are fixed at the vacuum and false.
Both singleton weights are one, so appending this site preserves the
sum and integral. We use Mathlib's measurePreserving_piFinSuccAbove,
MeasurePreserving.integral_comp' and Fin.snocEquiv (v4.36.0,
leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Apache-2.0). -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass

variable {L : ℕ}

def pad (F : Test L) : Test (L+1) := fun y B =>
  if B (Fin.last L) = UnrestrictedRecord.vacuum ∧ y (Fin.last L) = false then
    F (fun i => y i.castSucc) (fun i => B i.castSucc) else 0

theorem bal_vacuum : bal {UnrestrictedRecord.vacuum} = 1 := by
  have he : UnrestrictedRecord.ofBalanced ⁻¹' {UnrestrictedRecord.vacuum} = {empty} := by
    ext B
    exact UnrestrictedRecord.ofBalanced_eq_vacuum B
  rw [bal,Measure.map_apply UnrestrictedRecord.measurable_ofBalanced
    (measurableSet_singleton _),he,empty_mass]

private def removeLast (L : ℕ) :
    (Fin (L+1) → UnrestrictedRecord) ≃ᵐ UnrestrictedRecord × (Fin L → UnrestrictedRecord) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L+1) => UnrestrictedRecord) (Fin.last L)

private theorem removeLast_eq (B : Fin (L+1) → UnrestrictedRecord) :
    removeLast L B = (B (Fin.last L),fun i => B i.castSucc) := by
  change (B (Fin.last L),fun i => B ((Fin.last L).succAbove i)) = _
  rw [Fin.succAbove_last]

variable {μ : Law (L+1)} [∀ i, IsFiniteMeasure (μ i)] {F : Test L}

private theorem removeLast_preserving (hlast : μ (Fin.last L) = bal) :
    MeasurePreserving (removeLast L) (Measure.pi μ)
      (bal.prod (Measure.pi (fun i : Fin L => μ i.castSucc))) := by
  have h := measurePreserving_piFinSuccAbove μ (Fin.last L)
  simp only [Fin.succAbove_last,hlast] at h
  exact h

private def restrictVacuum (f : (Fin L → UnrestrictedRecord) → ℂ)
    (p : UnrestrictedRecord × (Fin L → UnrestrictedRecord)) : ℂ :=
  if p.1 = UnrestrictedRecord.vacuum then f p.2 else 0

private theorem restrictVacuum_integrable {ν : Measure (Fin L → UnrestrictedRecord)} [IsFiniteMeasure ν]
    {f : (Fin L → UnrestrictedRecord) → ℂ} (hf : Integrable f ν) :
    Integrable (restrictVacuum f) (bal.prod ν) := by
  refine ((hf.comp_snd bal).indicator (measurable_fst
      (measurableSet_singleton UnrestrictedRecord.vacuum))).congr (.of_forall fun p => ?_)
  simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,restrictVacuum]

theorem pad_integrable (hlast : μ (Fin.last L) = bal)
    (hf : ∀ y, Integrable (F y) (Measure.pi fun i : Fin L => μ i.castSucc))
    (y : Bits (L+1)) : Integrable (pad F y) (Measure.pi μ) := by
  by_cases hy : y (Fin.last L) = false
  · refine ((removeLast_preserving hlast).integrable_comp_of_integrable
      (restrictVacuum_integrable (hf (fun i => y i.castSucc)))).congr
        (.of_forall fun B => ?_)
    simp only [Function.comp_apply,restrictVacuum,removeLast_eq,pad,hy,and_true]
  · unfold pad
    simp [hy]

private theorem restrictVacuum_integral {ν : Measure (Fin L → UnrestrictedRecord)}
    [IsFiniteMeasure ν] {f : (Fin L → UnrestrictedRecord) → ℂ} (hf : Integrable f ν) :
    (∫ p, restrictVacuum f p ∂bal.prod ν) = ∫ B, f B ∂ν := by
  rw [integral_prod _ (restrictVacuum_integrable hf)]
  have he (A : UnrestrictedRecord) :
      (∫ B, restrictVacuum f (A,B) ∂ν) =
      ({UnrestrictedRecord.vacuum} : Set UnrestrictedRecord).indicator
        (fun _ => ∫ B, f B ∂ν) A := by
    by_cases h : A = UnrestrictedRecord.vacuum <;> simp [restrictVacuum,h,Set.indicator]
  simp_rw [he]
  rw [integral_indicator (measurableSet_singleton _),integral_singleton]
  simp [measureReal_def,bal_vacuum]

theorem evaluate_pad (hlast : μ (Fin.last L) = bal)
    (hf : ∀ y, Integrable (F y) (Measure.pi fun i : Fin L => μ i.castSucc)) :
    evaluate μ (pad F) = evaluate (fun i : Fin L => μ i.castSucc) F := by
  rw [evaluate,← (Fin.snocEquiv (fun _ : Fin (L+1) => Bool)).sum_comp,
    Fintype.sum_prod_type,Fintype.sum_bool]
  have ht (y : Bits L) :
      (∫ B, pad F (Fin.snoc y true) B ∂Measure.pi μ) = 0 := by
    simp [pad]
  simp only [Fin.snocEquiv_apply,ht,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he (B : Fin (L+1) → UnrestrictedRecord) :
      pad F (Fin.snoc y false) B = restrictVacuum (F y) (removeLast L B) := by
    simp [pad,restrictVacuum,removeLast_eq]
  simp_rw [he]
  rw [(removeLast_preserving hlast).integral_comp' (restrictVacuum (F y))]
  exact restrictVacuum_integral (hf y)

theorem answer_pad (hlast : μ (Fin.last L) = bal) {F : Test L} {c : ℂ} (h : Answer μ (pad F) c) :
    Answer (fun i : Fin L => μ i.castSucc) F c := by
  intro hf
  rw [← evaluate_pad hlast hf]
  exact h (pad_integrable hlast hf)

#print axioms answer_pad
end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
