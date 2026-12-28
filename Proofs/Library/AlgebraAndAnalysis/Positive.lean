import XXZ.Paper93BCancel

/-! Frozen 93B §8.6, limiting densities on x > 0. The nonnegativity
of one terminal row and (fus-endmerge) bound ξ by twice the merged row.
Thus a measurable, even representative with an exponential bound exists.
Also check absolute integrability of the logarithm for the actual image
measure, including the case of a vanishing centre density. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ENNReal
namespace XXZ.Paper93B.Mixed
open Step70.Angles

variable {p s : ℕ} {α : ℝ} {ρ : ℕ → ℝ → ℝ} {ξ η : ℝ → ℝ}

theorem EndMerge.congr (h : EndMerge α s ρ ξ) (he : ξ =ᵐ[positiveAxis] η) :
    EndMerge α s ρ η := by
  refine ⟨h.ordinary, ?_, ?_⟩
  · filter_upwards [he,h.left] with x hx hl
    rw [← hx]
    exact hl
  filter_upwards [he,h.right] with x hx hr
  rw [← hx]
  exact hr

theorem push_congr (p s : ℕ) (he : ξ =ᵐ[positiveAxis] η) : push p s ξ = push p s η := by
  unfold push
  refine congrArg _ (withDensity_congr_ae ?_)
  filter_upwards [he] with x hx
  rw [hx]

theorem representative (hp : 0 < p) (hs : p < s)
    (hm : EndMerge ((p:ℝ)/s) s ρ ξ) (hξ : AEMeasurable ξ positiveAxis)
    (hn : ∀ᵐ x ∂positiveAxis, 0 ≤ ξ x) (hl : ∀ᵐ x ∂positiveAxis, 0 ≤ ρ s x) :
    ∃ η, AxisDensity η ∧ (∀ x, 0 ≤ η x) ∧ ξ =ᵐ[positiveAxis] η := by
  let f := (Merged.row ((p:ℝ)/s) s s).density
  have hf : AxisDensity f := (Merged.symmetric hp hs s).1
  let η := fun x : ℝ => min |hξ.mk ξ (|x|)| (2*|f x|)
  have he : Measurable η :=
    (hξ.measurable_mk.comp measurable_abs).abs.min (measurable_const.mul hf.measurable.abs)
  have hn' (x : ℝ) : 0 ≤ η x := le_min (abs_nonneg _) (by positivity)
  obtain ⟨C,hC⟩ := hf.bound
  have hb (x : ℝ) : |η x| ≤ (2*C) * exp (-|x|) := by
    rw [abs_of_nonneg (hn' x),mul_assoc]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hC x) (by norm_num))
  refine ⟨η,⟨?_,he,?_,⟨_,hb⟩⟩,hn',?_⟩
  · exact (integrable_exp_neg_abs.const_mul _).mono' he.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)
  · intro x
    simp only [η,abs_neg,hf.even]
  have hf' : (fun x => ρ s x + ξ x / 2) =ᵐ[positiveAxis] f := by
    unfold f
    rw [(Merged.terminal ((p:ℝ)/s) (s:=s) (by omega)).1]
    exact hm.left
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hξ.ae_eq_mk,hn,hl,hf'] with x hx he h₀ h₁ h₂
  change ρ s x + ξ x/2 = f x at h₂
  unfold η
  rw [abs_of_pos (mem_Ioi.mp hx),← he,abs_of_nonneg h₀,min_eq_left]
  linarith [le_abs_self (f x)]

private theorem centre_integrable (p : ℕ) (hs : 0 < s) (hξ : AxisDensity ξ) :
    Integrable (fun z => ξ z.1 * ξ z.2 *
      log |centerImage p s z.1 - centerImage p s z.2|) positivePair := by
  obtain ⟨C,hC⟩ := hξ.bound
  refine (weightedPair_positive_integrable.const_mul (C*C*(2*s:ℝ))).mono' ?_ ?_
  · refine (((hξ.measurable.comp measurable_fst).mul (hξ.measurable.comp measurable_snd)).mul
      ?_).aestronglyMeasurable
    unfold centerImage
    fun_prop
  filter_upwards [positivePair_ae] with z hz
  have h := mul_le_mul (hC z.1) (hC z.2) (abs_nonneg _) ((abs_nonneg _).trans (hC z.1))
  rw [Real.norm_eq_abs,abs_mul,abs_mul,weightedPair]
  refine (mul_le_mul h (logCenter_bound p hs hz.1 hz.2.1 hz.2.2)
    (abs_nonneg _) (le_trans (by positivity) h)).trans_eq ?_
  ring

theorem push_integrable (p : ℕ) (hs : 0 < s) (hξ : AxisDensity ξ)
    (hn : ∀ᵐ x ∂positiveAxis, 0 ≤ ξ x) :
    Integrable (fun z : ℝ × ℝ => log |z.1-z.2|) ((push p s ξ).prod (push p s ξ)) := by
  have hm : Measurable (centerImage p s) := by unfold centerImage; fun_prop
  have hd : Measurable (fun x => ENNReal.ofReal (ξ x)) := hξ.measurable.ennreal_ofReal
  have hlog : Measurable (fun z : ℝ × ℝ => log |z.1-z.2|) := by fun_prop
  have hprod : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (ξ z.1) *
      ENNReal.ofReal (ξ z.2)) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  rw [push,Measure.map_prod_map _ _ hm hm,
    integrable_map_measure hlog.aestronglyMeasurable (hm.prodMap hm).aemeasurable,
    prod_withDensity hd hd,integrable_withDensity_iff_integrable_smul'
      hprod (Eventually.of_forall fun _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine (centre_integrable p hs hξ).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_snd.ae hn] with z h₁ h₂
  simp only [Function.comp_apply,Prod.map,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₁,
    ENNReal.toReal_ofReal h₂,smul_eq_mul]

/-- No continuity, even extension, integrability or transform assumptions on ξ.
All hypotheses about the limiting densities concern x > 0 only. -/
theorem lim_cancel_positive (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (hm : EndMerge ((p:ℝ)/s) s ρ ξ) (hξ : AEMeasurable ξ positiveAxis)
    (hn : ∀ᵐ x ∂positiveAxis, 0 ≤ ξ x) (hl : ∀ᵐ x ∂positiveAxis, 0 ≤ ρ s x) :
    Integrable (fun z : ℝ × ℝ => log |z.1-z.2|) ((push p s ξ).prod (push p s ξ)) ∧
      Merged.energy ((p:ℝ)/s) s (individual ((p:ℝ)/s) s ρ) +
        (s:ℝ)/4*logarithmicEnergy (push p s ξ) =
      Merged.energy ((p:ℝ)/s) s (Merged.row ((p:ℝ)/s) s) := by
  obtain ⟨η,hη,hn',he⟩ := representative hp hs hm hξ hn hl
  rw [push_congr p s he]
  exact ⟨push_integrable p (hp.trans hs) hη (Eventually.of_forall hn'),
    lim_cancel hp hs hr hη (Eventually.of_forall hn') (hm.congr he)⟩

/-- Only the two individual subsequential limits enter the averaging argument.
The equation for their sum follows from the row identities. -/
theorem retained_positive {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (E : ∀ n, Finset (Ω n)) (d : ℕ)
    (discard : ∀ᶠ n in atTop, fraction (E n) ≤ (n:ℝ)^d * exp (-√(n:ℝ)))
    (F H : ∀ n, Ω n → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (price : ∀ᶠ n in atTop, ∀ i, |F n i| + |H n i| ≤ C*log (2*n))
    (extract : ∀ m : ℕ → ℕ, StrictMono m → ∀ i : ∀ n, Ω (m n), (∀ n, i n ∉ E (m n)) →
      ∃ (j : ℕ → ℕ) (ρ : ℕ → ℝ → ℝ) (ξ : ℝ → ℝ), StrictMono j ∧
        AEMeasurable ξ positiveAxis ∧ (∀ᵐ x ∂positiveAxis, 0 ≤ ξ x) ∧
        (∀ᵐ x ∂positiveAxis, 0 ≤ ρ s x) ∧ EndMerge ((p:ℝ)/s) s ρ ξ ∧
        Tendsto (fun r => F (m (j r)) (i (j r))) atTop
          (𝓝 (Merged.energy ((p:ℝ)/s) s (individual ((p:ℝ)/s) s ρ))) ∧
        Tendsto (fun r => H (m (j r)) (i (j r))) atTop
          (𝓝 ((s:ℝ)/4*logarithmicEnergy (push p s ξ)))) :
    Tendsto (fun n => -2*log (sin (π*((p:ℝ)/s))) + branchMean (fun i => F n i + H n i))
      atTop (𝓝 (rationalDetValue p s)) := by
  rw [← Merged.value_eq_rationalDetValue hp hs hr,Merged.value]
  refine tendsto_const_nhds.add (Rational.retained E d discard F H hc price ?_)
  intro m hm i hi
  obtain ⟨j,ρ,ξ,hj,hξ,hn,hl,he,hF,hH⟩ := extract m hm i hi
  exact ⟨j,_,_,hj,(lim_cancel_positive hp hs hr he hξ hn hl).2,hF,hH⟩

#print axioms XXZ.Paper93B.Mixed.lim_cancel_positive
#print axioms XXZ.Paper93B.Mixed.retained_positive
end XXZ.Paper93B.Mixed
