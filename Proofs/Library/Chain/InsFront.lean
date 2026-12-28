import InsAnswers

/-! Remove a balanced first record. The evaluation of the remaining
sites is assumed only when all the inner integrals exist. Fubini gives
this condition almost everywhere, and the map from balanced records
transports that statement to pathMeasure.
We use ae_of_ae_map, integrable_map_measure, integral_map and
integral_prod_symm from Mathlib 4.36.0 (leanprover-community/mathlib4
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Apache-2.0). -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass

variable {n : ℕ} (μ : Law (n+1)) [∀ i, IsFiniteMeasure (μ i)]
    (F : Test (n+1)) (hμ : μ 0 = bal) (g : Record × Bool → ℂ)
    (h : ∀ (i : Bool) (A : Record), Answer (fun j : Fin n => μ j.succ)
      (fun x C => F (Fin.cons i x) (Fin.cons (UnrestrictedRecord.ofBalanced A) C)) (g (A,i)))

include hμ h in
private theorem front_section (hf : ∀ y, Integrable (F y) (Measure.pi μ)) (i : Bool) :
    Integrable (fun A => g (A,i)) pathMeasure ∧
    (∫ B, evaluate (fun j : Fin n => μ j.succ)
      (fun x C => F (Fin.cons i x) (Fin.cons B C)) ∂μ 0) =
      ∫ A, g (A,i) ∂pathMeasure := by
  let G (B : UnrestrictedRecord) := evaluate (fun j : Fin n => μ j.succ)
    (fun x C => F (Fin.cons i x) (Fin.cons B C))
  have hi : Integrable G (μ 0) := evaluate_cons_outer μ F hf i
  have ha := evaluate_cons_integrable μ F hf
  rw [hμ, bal] at hi ha
  have hm := UnrestrictedRecord.measurable_ofBalanced.aemeasurable (μ := pathMeasure)
  have he : G ∘ UnrestrictedRecord.ofBalanced =ᵐ[pathMeasure] fun A => g (A,i) := by
    filter_upwards [ae_of_ae_map hm ha] with A hA
    exact h i A (hA i)
  refine ⟨((integrable_map_measure hi.aestronglyMeasurable hm).mp hi).congr he, ?_⟩
  rw [hμ, bal]
  exact (integral_map hm hi.aestronglyMeasurable).trans (integral_congr_ae he)

include hμ h in
theorem answer_front_sum : Answer μ F (∑ i : Bool, ∫ A, g (A,i) ∂pathMeasure) := by
  intro hf
  rw [evaluate_cons μ F hf]
  exact Finset.sum_congr rfl fun i _ => (front_section μ F hμ g h hf i).2

private theorem integrable_tail_of_sections
    (hg : ∀ i : Bool, Integrable (fun A => g (A,i)) pathMeasure) : Integrable g tailLaw := by
  let H (i : Bool) := {t : Record × Bool | t.2 = i}.indicator (fun t => g (t.1,i))
  have hi (i : Bool) : Integrable (H i) tailLaw :=
    ((hg i).comp_fst (Measure.count : Measure Bool)).indicator
      (measurable_snd (measurableSet_singleton i))
  have he : g = H false + H true := by
    funext t
    rcases t with ⟨A, _ | _⟩ <;> simp [H, Set.indicator]
  rw [he]
  exact (hi false).add (hi true)

include hμ h in
theorem answer_front : Answer μ F (∫ t, g t ∂tailLaw) := by
  intro hf
  have hg := integrable_tail_of_sections g fun i => (front_section μ F hμ g h hf i).1
  rw [integral_prod_symm _ hg, integral_count]
  exact answer_front_sum μ F hμ g h hf

end XXZ.AnnalsGibbs.Original.Insertion
end
