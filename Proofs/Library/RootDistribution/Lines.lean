import Original56.Tests

/-!
From the distributional Laplacian to line measures (10_axisroots.tex:153-161).

`lines_of_tests`: if ∫ a(x)η(v) dσ₁ - ∫ a(x)η(v) dσ₂ = η(0) ∫ a h dκ for all test functions a on X and all C² functions η with
support in (-r, r), then σ₁ and σ₂ differ on X × (-r, r) by the measure h dκ on the line v = 0.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original

/-- **The line measure from the distributional identity.**  𝒜 is a set of bounded functions on X that determines finite measures.
If ∫ a(x)η(v) dσ₁ = ∫ a(x)η(v) dσ₂ + η(0) ∫ a h dκ for all a in 𝒜 and all C² functions η with values in [0, 1] and support in
(-r, r), then σ₁ = σ₂ + h dκ ⊗ δ₀ on X × (-r, r). -/
theorem lines_of_tests {X : Type*} [MeasurableSpace X] {κ : Measure X} {𝒜 : Set (X → ℝ)}
    (h𝒜 : ∀ a ∈ 𝒜, Measurable a ∧ ∃ C, ∀ x, |a x| ≤ C)
    (hdet : ∀ (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β], (∀ a ∈ 𝒜, ∫ x, a x ∂α = ∫ x, a x ∂β) → α = β)
    {σ₁ σ₂ : Measure (X × ℝ)} [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂] {h : X → ℝ} (hh : Integrable h κ) (h0 : ∀ᵐ x ∂κ, 0 ≤ h x)
    {r : ℝ} (hr : 0 < r) (H : ∀ a ∈ 𝒜, ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → (∀ y, η y ∈ Icc (0:ℝ) 1) →
      (∃ ρ < r, ∀ y, ρ < |y| → η y = 0) →
      ∫ p, a p.1 * η p.2 ∂σ₁ = ∫ p, a p.1 * η p.2 ∂σ₂ + η 0 * ∫ x, a x * h x ∂κ) :
    σ₁.restrict (univ ×ˢ Ioo (-r) r) =
      σ₂.restrict (univ ×ˢ Ioo (-r) r) + (κ.withDensity fun x => ENNReal.ofReal (h x)).map fun x => (x, (0:ℝ)) := by
  set ω : Measure X := κ.withDensity fun x => ENNReal.ofReal (h x) with hω
  have hfin : IsFiniteMeasure ω := isFiniteMeasure_withDensity_ofReal hh.2
  have hm : Measurable fun x : X => (x, (0:ℝ)) := by fun_prop
  have hωi : ∀ a ∈ 𝒜, ∫ x, a x ∂ω = ∫ x, a x * h x ∂κ := fun a _ => by
    rw [hω, integral_withDensity_eq_integral_toReal_smul₀ hh.1.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (h0.mono fun x hx => ?_)
    simp only [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  -- for fixed η: the measures ∫ 1_A(x) η(v) dσᵢ on X
  have stepX : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → (∀ y, η y ∈ Icc (0:ℝ) 1) → (∃ ρ < r, ∀ y, ρ < |y| → η y = 0) →
      ∀ A : Set X, MeasurableSet A →
        ∫ v, η v ∂(σ₁.restrict (A ×ˢ univ)).map Prod.snd = ∫ v, η v ∂(σ₂.restrict (A ×ˢ univ)).map Prod.snd + η 0 * ω.real A := by
    intro η hη h01 hs A hA
    have mη : Measurable fun p : X × ℝ => ENNReal.ofReal (η p.2) := (hη.continuous.measurable.comp measurable_snd).ennreal_ofReal
    have fin : ∀ (σ : Measure (X × ℝ)) [IsFiniteMeasure σ], IsFiniteMeasure (σ.withDensity fun p => ENNReal.ofReal (η p.2)) :=
      fun σ _ => isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top σ univ) (by
        refine (lintegral_mono fun p : X × ℝ => ENNReal.ofReal_le_one.2 (h01 p.2).2).trans_eq ?_
        rw [lintegral_one]))
    have iη : ∀ (σ : Measure (X × ℝ)) [IsFiniteMeasure σ] (a : X → ℝ), Measurable a →
        ∫ x, a x ∂((σ.withDensity fun p => ENNReal.ofReal (η p.2)).map Prod.fst) = ∫ p, a p.1 * η p.2 ∂σ := fun σ _ a ha => by
      rw [integral_map measurable_fst.aemeasurable ha.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul mη (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [ENNReal.toReal_ofReal (h01 p.2).1, smul_eq_mul, mul_comm]
    have f1 := fin σ₁
    have f2 := fin σ₂
    have e : (σ₁.withDensity fun p => ENNReal.ofReal (η p.2)).map Prod.fst =
        (σ₂.withDensity fun p => ENNReal.ofReal (η p.2)).map Prod.fst + (Real.toNNReal (η 0)) • ω := by
      refine hdet _ _ fun a ha => ?_
      obtain ⟨ma, C, hC⟩ := h𝒜 a ha
      have bd : ∀ (γ : Measure X) [IsFiniteMeasure γ], Integrable a γ := fun γ _ =>
        Integrable.of_bound ma.aestronglyMeasurable C (ae_of_all _ hC)
      rw [integral_add_measure (bd _) (bd _), iη σ₁ a ma, iη σ₂ a ma, integral_smul_nnreal_measure, hωi a ha, H a ha η hη h01 hs,
        NNReal.smul_def, Real.coe_toNNReal _ (h01 0).1, smul_eq_mul]
    have rd : ∀ (σ : Measure (X × ℝ)) [IsFiniteMeasure σ], ∫ v, η v ∂(σ.restrict (A ×ˢ univ)).map Prod.snd =
        ((σ.withDensity fun p => ENNReal.ofReal (η p.2)).map Prod.fst).real A := fun σ _ => by
      have h1 := iη σ (A.indicator 1) (measurable_one.indicator hA)
      rw [integral_indicator_one hA] at h1
      rw [h1, integral_map measurable_snd.aemeasurable hη.continuous.aestronglyMeasurable,
        ← integral_indicator (hA.prod MeasurableSet.univ)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      by_cases hp : p.1 ∈ A
      · simp [hp]
      · simp [hp]
    rw [rd σ₁, rd σ₂, e, measureReal_add_apply, measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (h01 0).1]
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hO : MeasurableSet (univ ×ˢ Ioo (-r) r : Set (X × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioo
  set δ : Measure ℝ := ENNReal.ofNNReal (ω.real A).toNNReal • Measure.dirac (0:ℝ) with hδ
  have f3 : IsFiniteMeasure δ := Measure.smul_finite _ ENNReal.coe_ne_top
  have key : ((σ₁.restrict (A ×ˢ univ)).map Prod.snd).restrict (Ioo (-r) r) =
      ((σ₂.restrict (A ×ˢ univ)).map Prod.snd + δ).restrict (Ioo (-r) r) := by
    refine ext_strip fun η hη h01 hs => ?_
    have bd : ∀ (γ : Measure ℝ) [IsFiniteMeasure γ], Integrable η γ := fun γ _ =>
      Integrable.of_bound hη.continuous.aestronglyMeasurable 1
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (h01 y).1]; exact (h01 y).2)
    rw [stepX η hη h01 hs A hA, integral_add_measure (bd _) (bd _), hδ, integral_smul_measure, integral_dirac,
      ENNReal.coe_toReal, Real.coe_toNNReal _ measureReal_nonneg, smul_eq_mul, mul_comm]
  have val : ∀ σ : Measure (X × ℝ), ((σ.restrict (A ×ˢ univ)).map Prod.snd) (B ∩ Ioo (-r) r) =
      (σ.restrict (univ ×ˢ Ioo (-r) r)) (A ×ˢ B) := fun σ => by
    rw [Measure.map_apply measurable_snd (hB.inter measurableSet_Ioo),
      Measure.restrict_apply (measurable_snd (hB.inter measurableSet_Ioo)), Measure.restrict_apply (hA.prod hB)]
    congr 1; ext p; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, and_true]; tauto
  have k2 := congrArg (fun γ => γ B) key
  simp only [hδ, Measure.restrict_apply hB, add_apply, smul_apply, smul_eq_mul] at k2
  rw [val, val] at k2
  rw [k2, add_apply]
  congr 1
  rw [Measure.map_apply hm (hA.prod hB), Measure.dirac_apply' _ (hB.inter measurableSet_Ioo)]
  by_cases hB0 : (0:ℝ) ∈ B
  · have e1 : (fun x : X => (x, (0:ℝ))) ⁻¹' A ×ˢ B = A := by ext x; simp [hB0]
    rw [e1, indicator_of_mem (show (0:ℝ) ∈ B ∩ Ioo (-r) r from ⟨hB0, by simpa using hr⟩), Pi.one_apply, mul_one, Measure.real,
      ← ENNReal.ofReal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have e1 : (fun x : X => (x, (0:ℝ))) ⁻¹' A ×ˢ B = ∅ := by ext x; simp [hB0]
    rw [e1, indicator_of_notMem (fun hx : (0:ℝ) ∈ B ∩ Ioo (-r) r => hB0 hx.1), mul_zero, measure_empty]

#print axioms lines_of_tests

end XXZ.AnnalsGibbs.TBA.Original
