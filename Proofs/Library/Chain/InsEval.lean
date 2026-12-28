import InsPhysical

/-! Split the sums over spins and the integrals over bond records at
the same cut. The law may vary with the bond, so in particular this
applies at the endpoints of an insertion. We use Measure.pi_eq,
measurePreserving_piFinSuccAbove and integral_prod from Mathlib 4.36.0,
leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0). -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass

abbrev Law (n : ℕ) := Fin n → Measure UnrestrictedRecord

variable {n m : ℕ}

def evaluate (μ : Law n) (f : Bits n → (Fin n → UnrestrictedRecord) → ℂ) : ℂ :=
  ∑ y, ∫ B, f y B ∂Measure.pi μ

theorem evaluate_zero (μ : Law 0) (f : Bits 0 → (Fin 0 → UnrestrictedRecord) → ℂ) :
    evaluate μ f = f Fin.elim0 Fin.elim0 := by
  rw [evaluate, Fintype.sum_unique, Measure.pi_of_empty μ Fin.elim0, integral_dirac]
  exact congrArg (fun y => f y Fin.elim0) (Subsingleton.elim _ _)

/-- The preimage of a rectangle under concatenation is the product of
its restrictions to the two intervals. -/
theorem append_preserving (μ : Law (n+m)) [∀ i, IsFiniteMeasure (μ i)] :
    MeasurePreserving
      (fun p : (Fin n → UnrestrictedRecord) × (Fin m → UnrestrictedRecord) =>
        Fin.append p.1 p.2)
      ((Measure.pi (fun i : Fin n => μ (Fin.castAdd m i))).prod
        (Measure.pi (fun j : Fin m => μ (Fin.natAdd n j))))
      (Measure.pi μ) := by
  let g := fun p : (Fin n → UnrestrictedRecord) × (Fin m → UnrestrictedRecord) =>
    Fin.append p.1 p.2
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left]
      exact (measurable_pi_apply i).comp measurable_fst
    | right j =>
      simp only [g, Fin.append_right]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hg, (Measure.pi_eq fun A hA => ?_).symm⟩
  have he : g ⁻¹' (univ.pi A) =
      (univ.pi fun i : Fin n => A (Fin.castAdd m i)) ×ˢ
      (univ.pi fun j : Fin m => A (Fin.natAdd n j)) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_pi, mem_univ, true_implies]
    constructor
    · intro h
      exact ⟨fun i => by simpa only [g, Fin.append_left] using h (Fin.castAdd m i),
        fun j => by simpa only [g, Fin.append_right] using h (Fin.natAdd n j)⟩
    · rintro ⟨h₁, h₂⟩ k
      induction k using Fin.addCases with
      | left i => simpa only [g, Fin.append_left] using h₁ i
      | right j => simpa only [g, Fin.append_right] using h₂ j
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hA), he, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

theorem cons_preserving (μ : Law (n+1)) [∀ i, IsFiniteMeasure (μ i)] :
    MeasurePreserving (fun p : UnrestrictedRecord × (Fin n → UnrestrictedRecord) =>
      Fin.cons p.1 p.2) ((μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ)))
        (Measure.pi μ) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  have he : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => UnrestrictedRecord) 0).symm) =
      (fun p : UnrestrictedRecord × (Fin n → UnrestrictedRecord) => Fin.cons p.1 p.2) := by
    funext p
    exact Fin.insertNth_zero' p.1 p.2
  rwa [he] at h

private theorem evaluate_prod {Y X A C : Type} [Fintype Y] [Fintype X]
    [MeasurableSpace A] [MeasurableSpace C] {ν : Measure A} {ξ : Measure C}
    [IsFiniteMeasure ν] [IsFiniteMeasure ξ] {μ : Law n}
    (e : Y × X ≃ Bits n) {g : A × C → Fin n → UnrestrictedRecord}
    (hg : MeasurePreserving g (ν.prod ξ) (Measure.pi μ))
    (f : Bits n → (Fin n → UnrestrictedRecord) → ℂ)
    (hf : ∀ y, Integrable (f y) (Measure.pi μ)) :
    evaluate μ f = ∑ y : Y, ∫ B, (∑ x : X, ∫ D, f (e (y,x)) (g (B,D)) ∂ξ) ∂ν := by
  rw [evaluate, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hi (x : X) : Integrable (fun p => f (e (y,x)) (g p)) (ν.prod ξ) :=
    hg.integrable_comp_of_integrable (hf (e (y,x)))
  rw [integral_finsetSum _ (fun x _ => (hi x).integral_prod_left)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hm := (hf (e (y,x))).aestronglyMeasurable
  rw [← hg.map_eq] at hm ⊢
  rw [integral_map hg.measurable.aemeasurable hm]
  exact integral_prod _ (hi x)

theorem evaluate_split (μ : Law (n+m)) [∀ i, IsFiniteMeasure (μ i)]
    (f : Bits (n+m) → (Fin (n+m) → UnrestrictedRecord) → ℂ)
    (hf : ∀ y, Integrable (f y) (Measure.pi μ)) :
    evaluate μ f = evaluate (fun i : Fin n => μ (Fin.castAdd m i))
      (fun y B => evaluate (fun j : Fin m => μ (Fin.natAdd n j))
        (fun x C => f (Fin.append y x) (Fin.append B C))) :=
  evaluate_prod (Fin.appendEquiv n m) (append_preserving μ) f hf

theorem evaluate_integrable (μ : Law (n+m)) [∀ i, IsFiniteMeasure (μ i)]
    (f : Bits (n+m) → (Fin (n+m) → UnrestrictedRecord) → ℂ)
    (hf : ∀ y, Integrable (f y) (Measure.pi μ)) :
    ∀ᵐ B ∂Measure.pi (fun i : Fin n => μ (Fin.castAdd m i)),
      ∀ y : Bits n, ∀ x : Bits m, Integrable (fun C => f (Fin.append y x) (Fin.append B C))
        (Measure.pi (fun j : Fin m => μ (Fin.natAdd n j))) :=
  ae_all_iff.mpr fun y => ae_all_iff.mpr fun x =>
    ((append_preserving μ).integrable_comp_of_integrable (hf (Fin.append y x))).prod_right_ae

theorem evaluate_cons (μ : Law (n+1)) [∀ i, IsFiniteMeasure (μ i)]
    (f : Bits (n+1) → (Fin (n+1) → UnrestrictedRecord) → ℂ)
    (hf : ∀ y, Integrable (f y) (Measure.pi μ)) :
    evaluate μ f = ∑ y : Bool, ∫ B, evaluate (fun i : Fin n => μ i.succ)
      (fun x C => f (Fin.cons y x) (Fin.cons B C)) ∂μ 0 :=
  evaluate_prod (Fin.consEquiv fun _ : Fin (n+1) => Bool) (cons_preserving μ) f hf

theorem evaluate_cons_integrable (μ : Law (n+1)) [∀ i, IsFiniteMeasure (μ i)]
    (f : Bits (n+1) → (Fin (n+1) → UnrestrictedRecord) → ℂ)
    (hf : ∀ y, Integrable (f y) (Measure.pi μ)) :
    ∀ᵐ B ∂μ 0, ∀ y : Bool, ∀ x : Bits n, Integrable (fun C => f (Fin.cons y x) (Fin.cons B C))
      (Measure.pi (fun i : Fin n => μ i.succ)) :=
  ae_all_iff.mpr fun y => ae_all_iff.mpr fun x =>
    ((cons_preserving μ).integrable_comp_of_integrable (hf (Fin.cons y x))).prod_right_ae

theorem evaluate_cons_outer (μ : Law (n+1)) [∀ i, IsFiniteMeasure (μ i)]
    (f : Bits (n+1) → (Fin (n+1) → UnrestrictedRecord) → ℂ)
    (hf : ∀ y, Integrable (f y) (Measure.pi μ)) (y : Bool) :
    Integrable (fun B => evaluate (fun i : Fin n => μ i.succ)
      (fun x C => f (Fin.cons y x) (Fin.cons B C))) (μ 0) := by
  unfold evaluate
  refine integrable_finsetSum _ fun x _ => ?_
  exact ((cons_preserving μ).integrable_comp_of_integrable (hf (Fin.cons y x))).integral_prod_left

end XXZ.AnnalsGibbs.Original.Insertion
end
