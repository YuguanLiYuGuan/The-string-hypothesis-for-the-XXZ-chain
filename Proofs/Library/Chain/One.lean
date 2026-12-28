import Kernel

/-! One transfer at fixed shared record, thermal/03_gibbs.tex:38–49.
Cauchy–Schwarz is applied only in the new record and occupation. Integrating
over the old ones recovers the site L² norm, up to their finite mass. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace XXZ.AnnalsGibbs.Original

def row (b Δ w : ℂ) (f : Triple → ℂ) (s : Triple) : ℂ :=
  ∫ q : Record × Bool, link b Δ w s (s.2.1,q) * f (s.2.1,q) ∂tailLaw

theorem ae_shared {p : Record → Prop} (hp : ∀ᵐ B ∂pathMeasure, p B) :
    ∀ᵐ s ∂siteLaw, p s.2.1 := by
  have h : ∀ᵐ q ∂tailLaw, p q.1 := Measure.quasiMeasurePreserving_fst.ae hp
  exact Measure.quasiMeasurePreserving_snd.ae h

theorem row_congr (b Δ w : ℂ) {f g : Triple → ℂ} (he : f =ᵐ[siteLaw] g) :
    row b Δ w f =ᵐ[siteLaw] row b Δ w g := by
  filter_upwards [ae_shared (Measure.ae_ae_eq_curry_of_prod he)] with s hs
  apply integral_congr_ae
  filter_upwards [hs] with q hq
  exact congrArg (link b Δ w s (s.2.1,q) * ·) hq

def rowWeight (b Δ w : ℂ) (q : Record × Bool) : ℝ :=
  cost b Δ w * ‖b ^ q.1.events.length‖

theorem rowWeight_memLp (b Δ w : ℂ) : MemLp (rowWeight b Δ w) 2 tailLaw := by
  have h := HilbertSchmidt.memLp_prod_mul (weight_memLp b)
    (memLp_const (μ := (Measure.count : Measure Bool)) (p := 2) (1:ℂ))
  simpa only [rowWeight, mul_one] using! h.norm.const_mul (cost b Δ w)

theorem link_slice_measurable (b Δ w : ℂ) (s : Triple) :
    Measurable (fun q : Record × Bool => link b Δ w s (s.2.1,q)) :=
  (link_measurable b Δ w).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem link_slice_memLp (b Δ w : ℂ) (s : Triple) :
    MemLp (fun q : Record × Bool => link b Δ w s (s.2.1,q)) 2 tailLaw :=
  (rowWeight_memLp b Δ w).mono' (link_slice_measurable b Δ w s).aestronglyMeasurable
    (.of_forall fun q => link_bound b Δ w s (s.2.1,q))

theorem row_integrable (b Δ w : ℂ) {f : Triple → ℂ} (hf : MemLp f 2 siteLaw) :
    ∀ᵐ s ∂siteLaw, Integrable
      (fun q : Record × Bool => link b Δ w s (s.2.1,q) * f (s.2.1,q)) tailLaw := by
  filter_upwards [ae_shared (HilbertSchmidt.memLp_slice hf)] with s hs
  exact MemLp.integrable_mul (link_slice_memLp b Δ w s) hs

theorem row_measurable (b Δ w : ℂ) (F : H) :
    AEStronglyMeasurable (row b Δ w F) siteLaw := by
  have hm : Measurable (fun p : Triple × (Record × Bool) => (p.1.2.1,p.2)) :=
    measurable_fst.snd.fst.prodMk measurable_snd
  exact (((link_measurable b Δ w).comp (measurable_fst.prodMk hm)).mul
    ((Lp.stronglyMeasurable F).measurable.comp hm)).aestronglyMeasurable.integral_prod_right'

/-- Summing over the old occupation and integrating out the old left record
only contributes this constant when the integrand depends on B alone. -/
def oldMass : ℝ≥0∞ := (Measure.count : Measure Bool) univ * pathMeasure univ

theorem lintegral_shared {g : Record → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ s : Triple, g s.2.1 ∂siteLaw) = (∫⁻ B, g B ∂pathMeasure) * oldMass := by
  unfold siteLaw tailLaw oldMass
  rw [lintegral_prod (fun s : Triple => g s.2.1) (hg.comp measurable_snd.fst).aemeasurable]
  simp only [lintegral_const]
  rw [lintegral_prod (fun q : Record × Bool => g q.1) (hg.comp measurable_fst).aemeasurable]
  simp only [lintegral_const]
  rw [lintegral_mul_const _ hg, mul_assoc]

theorem row_pointwise (b Δ w : ℂ) (F : H) (s : Triple) :
    ‖row b Δ w F s‖ₑ ^ (2 : ℝ) ≤ eLpNorm (rowWeight b Δ w) 2 tailLaw ^ (2 : ℝ) *
      (∫⁻ q : Record × Bool, ‖F (s.2.1,q)‖ₑ ^ (2 : ℝ) ∂tailLaw) := by
  have hm := link_slice_measurable b Δ w s
  have hf : Measurable (fun q : Record × Bool => F (s.2.1,q)) :=
    (Lp.stronglyMeasurable F).measurable.comp (measurable_const.prodMk measurable_id)
  have hb : eLpNorm (fun q : Record × Bool => link b Δ w s (s.2.1,q)) 2 tailLaw ≤
      eLpNorm (rowWeight b Δ w) 2 tailLaw :=
    eLpNorm_mono_real hm.aestronglyMeasurable (fun q => link_bound b Δ w s (s.2.1,q))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable] at hb
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hb
  have h := HilbertSchmidt.enorm_integralKernel_le_of_slice (x := s)
    (ν := tailLaw) (fun p : Triple × (Record × Bool) => link b Δ w p.1 (p.1.2.1,p.2))
    (fun q => F (s.2.1,q)) hm.aemeasurable.eNorm hf.aemeasurable.eNorm
  refine (ENNReal.rpow_le_rpow (h.trans (mul_le_mul_left hb _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

def rowConstant (b Δ w : ℂ) : ℝ≥0∞ :=
  eLpNorm (rowWeight b Δ w) 2 tailLaw * oldMass ^ (1 / (2 : ℝ))

theorem rowConstant_finite (b Δ w : ℂ) : rowConstant b Δ w < ⊤ := by
  apply ENNReal.mul_lt_top (rowWeight_memLp b Δ w).eLpNorm_lt_top
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

theorem row_estimate (b Δ w : ℂ) (F : H) :
    eLpNorm (row b Δ w F) 2 siteLaw ≤ rowConstant b Δ w * eLpNorm F 2 siteLaw := by
  have hf := (Lp.stronglyMeasurable F).measurable.eNorm.pow_const (2 : ℝ)
  have h : (∫⁻ s, ‖row b Δ w F s‖ₑ ^ (2 : ℝ) ∂siteLaw) ≤
      eLpNorm (rowWeight b Δ w) 2 tailLaw ^ (2 : ℝ) *
        ((∫⁻ t, ‖F t‖ₑ ^ (2 : ℝ) ∂siteLaw) * oldMass) := by
    refine (lintegral_mono (row_pointwise b Δ w F)).trans_eq ?_
    have hm : Measurable (fun B : Record =>
        ∫⁻ q : Record × Bool, ‖F (B,q)‖ₑ ^ (2 : ℝ) ∂tailLaw) := hf.lintegral_prod_right'
    rw [lintegral_const_mul _ (f := fun s : Triple =>
      ∫⁻ q : Record × Bool, ‖F (s.2.1,q)‖ₑ ^ (2 : ℝ) ∂tailLaw)
        (hm.comp measurable_snd.fst), lintegral_shared hm,
      ← lintegral_prod _ hf.aemeasurable]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (row_measurable b Δ w F),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable F), show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rowConstant]
  norm_num
  ac_rfl

theorem row_memLp (b Δ w : ℂ) (F : H) : MemLp (row b Δ w F) 2 siteLaw :=
  (row_estimate b Δ w F).trans_lt
    (ENNReal.mul_lt_top (rowConstant_finite b Δ w) (Lp.memLp F).eLpNorm_lt_top)

/-- Linear action of a single step on equivalence classes of functions. -/
def rowLinear (b Δ w : ℂ) : H →ₗ[ℂ] H where
  toFun F := (row_memLp b Δ w F).toLp _
  map_add' F G := by
    apply Lp.ext
    filter_upwards [(row_memLp b Δ w (F+G)).coeFn_toLp,
      row_congr b Δ w (Lp.coeFn_add F G),
      Lp.coeFn_add ((row_memLp b Δ w F).toLp _) ((row_memLp b Δ w G).toLp _),
      (row_memLp b Δ w F).coeFn_toLp, (row_memLp b Δ w G).coeFn_toLp,
      row_integrable b Δ w (Lp.memLp F), row_integrable b Δ w (Lp.memLp G)]
      with s hs he ha hf hg hF hG
    rw [hs, he, ha, Pi.add_apply, hf, hg, row, row, row, ← integral_add hF hG]
    simp only [Pi.add_apply, mul_add]
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [(row_memLp b Δ w (c • F)).coeFn_toLp,
      row_congr b Δ w (Lp.coeFn_smul c F),
      Lp.coeFn_smul c ((row_memLp b Δ w F).toLp _),
      (row_memLp b Δ w F).coeFn_toLp] with s hs he ha hf
    simp only [RingHom.id_apply]
    rw [hs, he, ha, Pi.smul_apply, hf, row, row, ← integral_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]

theorem rowLinear_bound (b Δ w : ℂ) (F : H) :
    ‖rowLinear b Δ w F‖ ≤ (rowConstant b Δ w).toReal * ‖F‖ := by
  have h : ⇑(rowLinear b Δ w F) =ᵐ[siteLaw] row b Δ w F :=
    (row_memLp b Δ w F).coeFn_toLp
  rw [Lp.norm_def, eLpNorm_congr_ae h, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (rowConstant_finite b Δ w).ne
    (Lp.memLp F).eLpNorm_ne_top) (row_estimate b Δ w F)

def oneStep (b Δ w : ℂ) : H →L[ℂ] H :=
  (rowLinear b Δ w).mkContinuous (rowConstant b Δ w).toReal (rowLinear_bound b Δ w)

theorem oneStep_ae (b Δ w : ℂ) (F : H) :
    ⇑(oneStep b Δ w F) =ᵐ[siteLaw] row b Δ w F :=
  (row_memLp b Δ w F).coeFn_toLp

theorem oneStep_bound (b Δ w : ℂ) :
    ‖oneStep b Δ w‖ ≤ (rowConstant b Δ w).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

end XXZ.AnnalsGibbs.Original
end
