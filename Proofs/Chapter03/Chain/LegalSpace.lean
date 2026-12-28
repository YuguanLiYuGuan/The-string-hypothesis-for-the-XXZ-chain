import Square

/-! The paper uses product measure restricted to admissible sites.
Restriction and extension by zero below identify this L² isometrically
with a closed subspace of the full product L². We use Mathlib's
memLp_indicator_iff_restrict, eLpNorm_indicator_eq_eLpNorm_restrict and
ContinuousLinearMap.isUnit_iff_bijective at fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0). -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

abbrev legalSet := {s : Triple | legal s}
abbrev legalLaw := siteLaw.restrict legalSet
abbrev LegalH := Lp ℂ 2 legalLaw

def restrictLegalLinear : H →ₗ[ℂ] LegalH where
  toFun f := ((Lp.memLp f).restrict legalSet).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (f + g)).restrict legalSet).coeFn_toLp,
      (Lp.coeFn_add f g).restrict (s := legalSet),
      Lp.coeFn_add (((Lp.memLp f).restrict legalSet).toLp _)
        (((Lp.memLp g).restrict legalSet).toLp _),
      ((Lp.memLp f).restrict legalSet).coeFn_toLp,
      ((Lp.memLp g).restrict legalSet).coeFn_toLp] with s hs h h' hf hg
    rw [hs,h,h',Pi.add_apply,Pi.add_apply,hf,hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (c • f)).restrict legalSet).coeFn_toLp,
      (Lp.coeFn_smul c f).restrict (s := legalSet),
      Lp.coeFn_smul c (((Lp.memLp f).restrict legalSet).toLp _),
      ((Lp.memLp f).restrict legalSet).coeFn_toLp] with s hs h h' hf
    rw [RingHom.id_apply,hs,h,h',Pi.smul_apply,Pi.smul_apply,hf]

def restrictLegal : H →L[ℂ] LegalH :=
  restrictLegalLinear.mkContinuous 1 (by
    intro f
    change ‖((Lp.memLp f).restrict legalSet).toLp _‖ ≤ _
    rw [Lp.norm_toLp,one_mul,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ Measure.restrict_le_self))

theorem restrictLegal_ae (f : H) : ⇑(restrictLegal f) =ᵐ[legalLaw] f :=
  ((Lp.memLp f).restrict legalSet).coeFn_toLp

theorem zeroExtension_memLp (f : LegalH) : MemLp (legalSet.indicator f) 2 siteLaw :=
  (memLp_indicator_iff_restrict legal_measurable.nullMeasurableSet).mpr (Lp.memLp f)

def extendLegal : LegalH →ₗᵢ[ℂ] H where
  toFun f := (zeroExtension_memLp f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(zeroExtension_memLp (f+g)).coeFn_toLp,
      (ae_eq_restrict_iff_indicator_ae_eq legal_measurable).mp (Lp.coeFn_add f g),
      Lp.coeFn_add ((zeroExtension_memLp f).toLp _) ((zeroExtension_memLp g).toLp _),
      (zeroExtension_memLp f).coeFn_toLp, (zeroExtension_memLp g).coeFn_toLp]
      with s hs h h' hf hg
    rw [hs,h,h',Pi.add_apply,hf,hg]
    by_cases hmem : s ∈ legalSet <;> simp [hmem]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(zeroExtension_memLp (c • f)).coeFn_toLp,
      (ae_eq_restrict_iff_indicator_ae_eq legal_measurable).mp (Lp.coeFn_smul c f),
      Lp.coeFn_smul c ((zeroExtension_memLp f).toLp _), (zeroExtension_memLp f).coeFn_toLp]
      with s hs h h' hf
    rw [RingHom.id_apply,hs,h,h',Pi.smul_apply,hf]
    by_cases hmem : s ∈ legalSet <;> simp [hmem]
  norm_map' f := by
    change ‖(zeroExtension_memLp f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict legal_measurable.nullMeasurableSet,
      Lp.norm_def]

theorem extendLegal_ae (f : LegalH) : ⇑(extendLegal f) =ᵐ[siteLaw] legalSet.indicator f :=
  (zeroExtension_memLp f).coeFn_toLp

theorem restrict_extend (f : LegalH) : restrictLegal (extendLegal f) = f := by
  apply Lp.ext
  refine (restrictLegal_ae _).trans ((extendLegal_ae f).restrict.trans ?_)
  filter_upwards [ae_restrict_mem legal_measurable] with s hs
  exact indicator_of_mem hs _

theorem extend_restrict_ae (f : H) :
    ⇑(extendLegal (restrictLegal f)) =ᵐ[siteLaw] legalSet.indicator f :=
  (extendLegal_ae _).trans
    ((ae_eq_restrict_iff_indicator_ae_eq legal_measurable).mp (restrictLegal_ae f))

theorem legal_supported_iff (f : H) :
    extendLegal (restrictLegal f) = f ↔ ∀ᵐ s ∂siteLaw, ¬ legal s → f s = 0 := by
  have he := extend_restrict_ae f
  constructor
  · intro h
    rw [h] at he
    filter_upwards [he] with s hs
    intro hn
    exact hs.trans (indicator_of_notMem hn _)
  · intro h
    apply Lp.ext
    filter_upwards [he,h] with s hs hn
    rw [hs]
    by_cases ht : legal s
    · exact indicator_of_mem ht _
    · exact (indicator_of_notMem ht _).trans (hn ht).symm

theorem extendLegal_range :
    Set.range extendLegal = {f : H | ∀ᵐ s ∂siteLaw, ¬ legal s → f s = 0} := by
  ext f
  change f ∈ Set.range extendLegal ↔ ∀ᵐ s ∂siteLaw, ¬ legal s → f s = 0
  rw [← legal_supported_iff]
  exact ⟨by rintro ⟨g,rfl⟩; rw [restrict_extend],fun h => ⟨_,h⟩⟩

theorem extendLegal_closed : IsClosed (Set.range extendLegal) := by
  have hr : Set.range extendLegal = {f : H | extendLegal (restrictLegal f) = f} := by
    rw [extendLegal_range]
    exact Set.ext fun f => (legal_supported_iff f).symm
  rw [hr]
  exact isClosed_eq (extendLegal.continuous.comp restrictLegal.continuous) continuous_id

theorem link_ignore_illegal (b Δ w : ℂ) (s t : Triple) (f : Triple → ℂ) :
    link b Δ w s t * legalSet.indicator f t = link b Δ w s t * f t := by
  by_cases ht : legal t
  · rw [indicator_of_mem ht]
  · simp [link,ht]

theorem row_ignore_illegal (b Δ w : ℂ) (f : Triple → ℂ) :
    row b Δ w (legalSet.indicator f) = row b Δ w f := by
  funext s
  simp only [row,link_ignore_illegal]

theorem oneStep_ignore_illegal (b Δ w : ℂ) (f : H) :
    oneStep b Δ w (extendLegal (restrictLegal f)) = oneStep b Δ w f := by
  apply Lp.ext
  refine ((oneStep_ae _ _ _ _).trans (row_congr _ _ _ (extend_restrict_ae f))).trans ?_
  rw [row_ignore_illegal]
  exact (oneStep_ae _ _ _ _).symm

theorem oneStep_supported (b Δ w : ℂ) (f : H) :
    ∀ᵐ s ∂siteLaw, ¬ legal s → oneStep b Δ w f s = 0 := by
  filter_upwards [oneStep_ae b Δ w f] with s hs
  intro h
  simp [hs,row,link,h]

theorem oneStep_extend_restrict (b Δ w : ℂ) (f : H) :
    extendLegal (restrictLegal (oneStep b Δ w f)) = oneStep b Δ w f :=
  (legal_supported_iff _).mpr (oneStep_supported _ _ _ _)

def legalStep (b Δ w : ℂ) : LegalH →L[ℂ] LegalH :=
  restrictLegal.comp ((oneStep b Δ w).comp extendLegal.toContinuousLinearMap)

theorem extendLegal_step (b Δ w : ℂ) (f : LegalH) :
    extendLegal (legalStep b Δ w f) = oneStep b Δ w (extendLegal f) :=
  oneStep_extend_restrict b Δ w (extendLegal f)

theorem restrictLegal_step (b Δ w : ℂ) (f : H) :
    legalStep b Δ w (restrictLegal f) = restrictLegal (oneStep b Δ w f) :=
  congrArg restrictLegal (oneStep_ignore_illegal b Δ w f)

theorem legalStep_ae (b Δ w : ℂ) (f : LegalH) :
    ⇑(legalStep b Δ w f) =ᵐ[legalLaw] row b Δ w f := by
  refine (restrictLegal_ae (oneStep b Δ w (extendLegal f))).trans ?_
  have h := (oneStep_ae b Δ w (extendLegal f)).trans
    (row_congr b Δ w (extendLegal_ae f))
  rw [row_ignore_illegal] at h
  exact h.restrict

theorem row_transfer_restricted (b Δ w : ℂ) (f : LegalH) (s : Site)
    (hi : Integrable (fun q : Record × Bool =>
      link b Δ w (tripleOf s) (s.right,q) * f (s.right,q)) tailLaw) :
    row b Δ w f (tripleOf s) = transfer pathMeasure b Δ w (⇑f ∘ tripleOf) s := by
  unfold row transfer
  simp_rw [integrand_eq]
  exact (integral_prod_symm _ hi).trans (by rw [integral_count, Fintype.sum_bool, add_comm])

/-- On the admissible triples the operator agrees almost everywhere with
the original sum of two record integrals. Integrability is inherited from
the zero extension before removing the indicator. -/
theorem legalStep_transfer (b Δ w : ℂ) (f : LegalH) :
    ∀ᵐ s ∂legalLaw, ∀ h : legal s, legalStep b Δ w f s =
      transfer pathMeasure b Δ w (⇑f ∘ tripleOf) ⟨s.1,s.2.1,s.2.2,h⟩ := by
  have hi := row_integrable b Δ w (zeroExtension_memLp f)
  simp only [link_ignore_illegal] at hi
  filter_upwards [legalStep_ae b Δ w f, ae_restrict_of_ae hi] with s hs hint
  intro h
  exact hs.trans (row_transfer_restricted b Δ w f ⟨s.1,s.2.1,s.2.2,h⟩ hint)

theorem compact_legalStep_sq (b Δ w : ℂ) :
    IsCompactOperator (legalStep b Δ w ^ 2 : LegalH →L[ℂ] LegalH) := by
  have he : ⇑(legalStep b Δ w ^ 2 : LegalH →L[ℂ] LegalH) =
      ⇑restrictLegal ∘ (⇑(oneStep b Δ w ^ 2 : H →L[ℂ] H) ∘ ⇑extendLegal) := by
    funext f
    rw [pow_two,pow_two,mul_apply_eq_comp,Function.comp_apply,Function.comp_apply,
      mul_apply_eq_comp,← extendLegal_step,← extendLegal_step,restrict_extend]
  rw [he]
  exact ((compact_oneStep_sq b Δ w).comp_clm extendLegal.toContinuousLinearMap).clm_comp
    restrictLegal

theorem extendLegal_eigen_iff (b Δ w μ : ℂ) (f : LegalH) :
    oneStep b Δ w (extendLegal f) = μ • extendLegal f ↔ legalStep b Δ w f = μ • f := by
  rw [← extendLegal_step, ← map_smul, extendLegal.injective.eq_iff]

theorem legalStep_eigen_iff (b Δ w : ℂ) {μ : ℂ} (hμ : μ ≠ 0) :
    (∃ f : LegalH, f ≠ 0 ∧ legalStep b Δ w f = μ • f) ↔
    (∃ F : H, F ≠ 0 ∧ oneStep b Δ w F = μ • F) := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨extendLegal f,fun h => hf (extendLegal.injective (h.trans (map_zero _).symm)),
      (extendLegal_eigen_iff _ _ _ _ _).mpr he⟩
  · rintro ⟨F,hF,he⟩
    refine ⟨restrictLegal F,?_,?_⟩
    · intro hz
      apply smul_ne_zero hμ hF
      rw [← he,← oneStep_ignore_illegal,hz,map_zero,map_zero]
    · rw [restrictLegal_step,he,map_smul]

section Composition
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- If μx − BAx = By then (y + Ax)/μ solves the resolvent equation for AB. -/
theorem bijective_comp_swap (A : E →L[ℂ] F) (B : F →L[ℂ] E) {μ : ℂ} (hμ : μ ≠ 0)
    (h : Function.Bijective (fun x : E => μ • x - B (A x))) :
    Function.Bijective (fun y : F => μ • y - A (B y)) := by
  constructor
  · intro y z he
    change μ • y - A (B y) = μ • z - A (B z) at he
    have hb : B y = B z := by
      apply h.1
      simpa only [map_sub,map_smul] using congrArg B he
    rw [hb,sub_left_inj] at he
    exact smul_right_injective F hμ he
  · intro y
    obtain ⟨x,hx⟩ := h.2 (B y)
    change μ • x - B (A x) = B y at hx
    refine ⟨μ⁻¹ • (y + A x),?_⟩
    dsimp only
    rw [smul_inv_smul₀ hμ,map_smul,map_add,← hx,sub_add_cancel,inv_smul_smul₀ hμ,
      add_sub_cancel_right]

theorem spectrum_comp_swap [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℂ] F) (B : F →L[ℂ] E) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ (B.comp A) ↔ μ ∈ spectrum ℂ (A.comp B) := by
  rw [spectrum.mem_iff,spectrum.mem_iff,ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective]
  exact not_congr ⟨bijective_comp_swap A B hμ,bijective_comp_swap B A hμ⟩

end Composition

/-- At zero, the full space can contain additional null vectors supported
on inadmissible sites. All nonzero spectral points agree. -/
theorem legalStep_spectrum_iff (b Δ w : ℂ) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ (legalStep b Δ w) ↔ μ ∈ spectrum ℂ (oneStep b Δ w) := by
  let A := (oneStep b Δ w).comp extendLegal.toContinuousLinearMap
  have he : A.comp restrictLegal = oneStep b Δ w :=
    ContinuousLinearMap.ext (oneStep_ignore_illegal b Δ w)
  have h := spectrum_comp_swap A restrictLegal hμ
  rw [he] at h
  exact h

theorem legalStep_spectralRadius (b Δ w : ℂ) :
    spectralRadius ℂ (legalStep b Δ w) = spectralRadius ℂ (oneStep b Δ w) := by
  rw [spectralRadius_eq_of_unital,spectralRadius_eq_of_unital]
  apply iSup_congr
  intro μ
  by_cases hμ : μ = 0
  · simp [hμ]
  · simp only [legalStep_spectrum_iff b Δ w hμ]

end XXZ.AnnalsGibbs.Original
end
