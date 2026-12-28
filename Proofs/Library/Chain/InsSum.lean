import InsMeasure

/-! A single signed integral on bond records. All orders are present,
including odd orders when the initial and final configurations differ. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
variable {L : ℕ}

def amplitude (b z Δ : ℝ) (x y : Bits L) (B : Fin L → UnrestrictedRecord) : ℝ :=
  if Accept x y B then b ^ count B * Real.exp (exponentOn b z Δ y B) else 0

def signed (b z Δ : ℝ) (x y : Bits L) (k : ℕ) (B : Fin L → UnrestrictedRecord) : ℝ :=
  (if b < 0 then (-1:ℝ)^k else 1) * (density b z Δ k x y B).toReal

theorem signed_measurable (b z Δ : ℝ) (x y : Bits L) (k : ℕ) :
    Measurable (signed b z Δ x y k) :=
  measurable_const.mul (density_measurable b z Δ k x y).ennreal_toReal

theorem signed_enorm (b z Δ : ℝ) (x y : Bits L) (k : ℕ) (B : Fin L → UnrestrictedRecord) :
    ‖signed b z Δ x y k B‖ₑ = density b z Δ k x y B := by
  have he : |(if b < 0 then (-1:ℝ)^k else 1)| = 1 := by split <;> simp [abs_pow]
  have hf : density b z Δ k x y B ≠ ∞ := by unfold density; split <;> finiteness
  rw [signed,Real.eNorm_eq_ofReal_abs,abs_mul,he,one_mul,abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf]

theorem sum_signed (b z Δ : ℝ) (x y : Bits L) (B : Fin L → UnrestrictedRecord) :
    (∑' k, signed b z Δ x y k B) = amplitude b z Δ x y B := by
  rw [tsum_eq_single (count B) (fun k hk => by simp [signed,density,Ne.symm hk])]
  by_cases h : Accept x y B
  · simp only [signed,density,amplitude,h,and_true,ite_true,ENNReal.toReal_ofReal (by positivity :
      0 ≤ |b|^count B * Real.exp (exponentOn b z Δ y B))]
    split
    · rename_i hn
      rw [abs_of_neg hn, ← mul_assoc, ← mul_pow, neg_one_mul,neg_neg]
    · rename_i hn
      rw [abs_of_nonneg (le_of_not_gt hn),one_mul]
  · simp [signed,density,amplitude,h]

theorem signed_integral (b z Δ : ℝ) (x y : Bits L) (k : ℕ) :
    (∫ B, signed b z Δ x y k B ∂bonds L) = hopTerm b z Δ L k 1 x y := by
  have hf : ∀ᵐ B ∂bonds L, density b z Δ k x y B < ∞ :=
    .of_forall fun B => by unfold density; split <;> finiteness
  simp only [signed, integral_const_mul,
    integral_toReal (density_measurable b z Δ k x y).aemeasurable hf,
    integral_density, hopTerm_openGrade]

theorem matrix_dyson (b z Δ : ℝ) (x y : Bits L) :
    HasSum (fun k => (hopTerm b z Δ L k 1 x y : ℂ))
      (NormedSpace.exp (freeExponent b z Δ L) x y) := by
  let ev : Physical L →+ ℂ := ⟨⟨fun A => A x y,rfl⟩,fun _ _ => rfl⟩
  have h := (Dyson.hasSum_dysonTerm
    (Matrix.diagonal (fun v => (diagonalEnergy b z Δ v : ℂ))) (hopping b L) 1).map ev
      (continuous_id.matrix_elem x y)
  rw [freeExponent_decomposition]
  have he (A : Physical L) : ev A = A x y := rfl
  simpa only [Function.comp_def, he, one_smul, dysonTerm_entry] using h

theorem absolute_integral_sum (b z Δ : ℝ) (x y : Bits L) :
    (∑' k, ∫⁻ B, ‖signed b z Δ x y k B‖ₑ ∂bonds L) ≠ ∞ := by
  have hs := (Complex.hasSum_re (matrix_dyson b z Δ x y)).summable.abs.tsum_ofReal_ne_top
  simpa only [signed_enorm,integral_density,openGrade_eq_abs_hopTerm,Complex.ofReal_re] using hs

theorem amplitude_integrable (b z Δ : ℝ) (x y : Bits L) :
    Integrable (amplitude b z Δ x y) (bonds L) := by
  have hm : Measurable (amplitude b z Δ x y) := by
    apply Measurable.ite (accept_measurable x y) _ measurable_const
    exact ((measurable_of_countable (fun k : ℕ => b ^ k)).comp
      (count_measurable L)).mul (exponent_measurable b z Δ y).exp
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have h := (absolute_integral_sum b z Δ x y).lt_top
  rw [← lintegral_tsum (fun k => (signed_measurable b z Δ x y k).eNorm.aemeasurable)] at h
  exact lt_of_le_of_lt (lintegral_mono (fun B => by
    rw [← sum_signed]
    exact eNorm_tsum_le_tsum_eNorm)) h

theorem free_entry (b z Δ : ℝ) (x y : Bits L) :
    (NormedSpace.exp (freeExponent b z Δ L)) x y =
      ((∫ B, amplitude b z Δ x y B ∂bonds L : ℝ) : ℂ) := by
  have h := integral_tsum (fun k => (signed_measurable b z Δ x y k).aestronglyMeasurable)
    (absolute_integral_sum b z Δ x y)
  simp only [sum_signed,signed_integral] at h
  rw [h,Complex.ofReal_tsum, (matrix_dyson b z Δ x y).tsum_eq]

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
