import ProductWeight

/-! Splitting the first record of a finite product integral.
We use Mathlib's measurePreserving_piFinSuccAbove at zero and Tonelli's
theorem for the finite path measure, without normalizing its mass. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass

variable {n : ℕ}

private theorem cons_preserving (n : ℕ) :
    MeasurePreserving (fun p : Record × (Fin n → Record) => Fin.cons p.1 p.2)
      (pathMeasure.prod (Measure.pi (fun _ : Fin n => pathMeasure)))
      (Measure.pi (fun _ : Fin (n+1) => pathMeasure)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => pathMeasure) 0).symm
  have he : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Record) 0).symm) =
      (fun p : Record × (Fin n → Record) => Fin.cons p.1 p.2) := by
    funext p
    exact Fin.insertNth_zero' p.1 p.2
  rwa [he] at h

def sumPaths (f : Bits n → (Fin n → Record) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x, ∫⁻ B, f x B ∂Measure.pi (fun _ => pathMeasure)

theorem sumPaths_zero (f : Bits 0 → (Fin 0 → Record) → ℝ≥0∞) :
    sumPaths f = f default (fun _ => empty) := by
  rw [sumPaths, Fintype.sum_unique, Measure.pi_of_empty _ (fun _ => empty), lintegral_dirac]
  exact congrArg (fun x => f x (fun _ => empty)) (Subsingleton.elim _ _)

theorem sumPaths_succ (f : Bits (n+1) → (Fin (n+1) → Record) → ℝ≥0∞)
    (hf : ∀ x, Measurable (f x)) :
    sumPaths f = ∑ i : Bool, ∫⁻ A,
      sumPaths (fun x B => f (Fin.cons i x) (Fin.cons A B)) ∂pathMeasure := by
  unfold sumPaths
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm (x : Bits n) : Measurable (fun p : Record × (Fin n → Record) =>
      f (Fin.cons i x) (Fin.cons p.1 p.2)) :=
    (hf _).comp (cons_preserving n).measurable
  rw [lintegral_finsetSum _ (fun x _ => (hm x).lintegral_prod_right')]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.consEquiv_apply, ← (cons_preserving n).lintegral_comp (hf _)]
  exact lintegral_prod _ (hm x).aemeasurable

theorem sumPaths_const_mul (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : Bits n → (Fin n → Record) → ℝ≥0∞) :
    sumPaths (fun x B => c * f x B) = c * sumPaths f := by
  simp only [sumPaths, Finset.mul_sum, lintegral_const_mul' _ _ hc]

theorem tailLaw_lintegral (f : Record × Bool → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, f q ∂tailLaw) = ∑ i : Bool, ∫⁻ A, f (A,i) ∂pathMeasure := by
  rw [tailLaw, lintegral_prod_symm' f hf, lintegral_count, tsum_fintype]

theorem siteLaw_lintegral_left (b z : ℝ) (f : Triple → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, ENNReal.ofReal (leftWeight b z s) * f s ∂siteLaw) =
      ∑ i : Bool, ∫⁻ A, ENNReal.ofReal (leftWeight b z (empty,A,i)) * f (empty,A,i)
        ∂pathMeasure := by
  let g (s : Triple) := ENNReal.ofReal (leftWeight b z s) * f s
  have hm : Measurable g := (left_measurable b z).ennreal_ofReal.mul hf
  let F (D : Record) := ∫⁻ q, g (D,q) ∂tailLaw
  have he : F = ({empty} : Set Record).indicator F := by
    funext D
    by_cases h : D = empty
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      simp [F,g,leftWeight,h]
  change (∫⁻ s, g s ∂siteLaw) = _
  rw [siteLaw, lintegral_prod g hm.aemeasurable]
  change (∫⁻ D, F D ∂pathMeasure) = _
  rw [he, lintegral_indicator (measurableSet_singleton _), lintegral_singleton, empty_mass]
  simpa only [one_mul, mul_one] using
    tailLaw_lintegral (fun q => g (empty,q)) (hm.comp (measurable_const.prodMk measurable_id))

end XXZ.AnnalsGibbs.Original
