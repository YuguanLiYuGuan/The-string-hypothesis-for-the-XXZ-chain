import XXZ.PhaseFourActual
import XXZ.PhaseThreeGeneratingProbability
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Corollary 3.5, p. 25. The samples depend on n. We estimate the difference
of the two empirical integrals on each finite set of lines before passing to the limit. -/

noncomputable section
open Polynomial Filter Finset MeasureTheory ProbabilityTheory Measure
open scoped Topology ENNReal NNReal
namespace XXZ.Paper93B.Fluct
open Step33 Step34 Step37 Step61 Step61.Site Step61.Specialize PhaseThreeCount

variable {n s p : ℕ}

theorem line_count_pos (n : ℕ) : 0 < Fintype.card (Word n) := by
  rw [sector_card]
  exact Nat.choose_pos (by omega)

/-- Push-forward from one atom of mass 1/D per line in the saturated frame. -/
def lineLaw (x : Word n → ℝ) : ProbabilityMeasure ℝ :=
  ⟨(Fintype.card (Word n) : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i), ⟨by
    rw [smul_apply, sum_apply]
    simp only [measure_univ, sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (line_count_pos n).ne') (by simp)⟩⟩

theorem integral_lineLaw (x : Word n → ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂(lineLaw x)) = (∑ i, f (x i)) / (Fintype.card (Word n) : ℝ) := by
  change (∫ t, f t ∂((Fintype.card (Word n) : ℝ≥0∞)⁻¹ •
    ∑ i, Measure.dirac (x i))) = _
  rw [integral_smul_measure, integral_finsetSum_measure
    (μ := fun i => Measure.dirac (x i)) (f := f) (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem integral_lineLaw_dist (x y : Word n → ℝ) {c : ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (h : ∀ i, dist (x i) (y i) ≤ c) :
    dist (∫ t, f t ∂(lineLaw x)) (∫ t, f t ∂(lineLaw y)) ≤ K * c := by
  have hc : (0:ℝ) < Fintype.card (Word n) := by exact_mod_cast line_count_pos n
  rw [integral_lineLaw, integral_lineLaw, Real.dist_eq, ← sub_div, ← sum_sub_distrib,
    abs_div, abs_of_pos hc, div_le_iff₀ hc, mul_comm ((K:ℝ) * c)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := (univ : Finset (Word n))) fun i _ =>
      show |f (x i) - f (y i)| ≤ K * c by
        rw [← Real.dist_eq]
        exact hf.dist_le_mul_of_le (h i))

/-- Uniform perturbation for empirical measures with changing sample spaces. -/
theorem lineLaw_tendsto {x y : (n : ℕ) → Word n → ℝ} {c : ℕ → ℝ}
    {μ : ProbabilityMeasure ℝ} (hx : Tendsto (fun n => lineLaw (x n)) atTop (𝓝 μ))
    (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ i, dist (x n i) (y n i) ≤ c n) :
    Tendsto (fun n => lineLaw (y n)) atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f hb ⟨K,hf⟩
  apply (tendsto_iff_forall_lipschitz_integral_tendsto.mp hx f hb ⟨K,hf⟩).congr_dist
  have hl := hc.const_mul (K:ℝ)
  rw [mul_zero] at hl
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (h.mono fun n e => integral_lineLaw_dist (x n) (y n) hf e) hl

def scaledVariance (s : ℕ) : ℝ≥0 :=
  ⟨(Real.log 2)^2, sq_nonneg _⟩ * Fibres.variance s

theorem variance_eq (hs : 2 ≤ s) :
    (Fibres.variance s : ℝ) = ((s:ℝ)^2-1)/(3*(s:ℝ)^4) := by
  have h : (2:ℝ) ≤ s := by exact_mod_cast hs
  exact Real.coe_toNNReal _ (div_nonneg (by nlinarith) (by positivity))

theorem scaledVariance_eq (hs : 2 ≤ s) :
    (scaledVariance s : ℝ) = (Real.log 2)^2 * (((s:ℝ)^2-1)/(3*(s:ℝ)^4)) := by
  change (Real.log 2)^2 * (Fibres.variance s : ℝ) = _
  rw [variance_eq hs]

theorem lineLaw_scale (x : Word n → ℝ) (a : ℝ) :
    (lineLaw x).map (a * ·) = lineLaw (fun i => a * x i) := by
  apply Subtype.ext
  change ((Fintype.card (Word n) : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)).map (a * ·) = _
  rw [Measure.map_smul _ (by fun_prop), Measure.map_finset_sum (by fun_prop)]
  simp only [Measure.map_dirac]
  rfl

def logError (n : ℕ) : ℝ := Real.log (2*(n:ℝ)+1)/(2*Real.sqrt n)

theorem logError_tendsto : Tendsto logError atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := (tendsto_const_nhds (x := Real.log 3)).div_atTop ht
  have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h := (h₁.div_const 2).add h₂
  rw [zero_div, zero_add] at h
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)) ?_ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  change logError n ≤ Real.log 3 / Real.sqrt n / 2 + Real.log (Real.sqrt n) / Real.sqrt n
  calc
    logError n ≤ Real.log (3*(n:ℝ))/(2*Real.sqrt n) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (by positivity)
    _ = _ := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity)]
      ring

def centered (n s k : ℕ) : ℝ := ((k:ℝ) - n/(s:ℝ)^2)/Real.sqrt n

/-- L = 2n, with d the dimension of the unsaturated common eigenspace. -/
def logStatistic (n s d : ℕ) : ℝ :=
  Real.sqrt n * (Real.log d / (2*(n:ℝ)) - Real.log 2 / (s:ℝ)^2)

theorem logStatistic_dist {k : ℕ} (hn : 0 < n) (hs : 2 ≤ s) (hk : k ≤ n) :
    dist (Real.log 2 * centered n s k) (logStatistic n s k.centralBinom) ≤ logError n := by
  have hn' : (0:ℝ) < n := by positivity
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have he : logStatistic n s k.centralBinom - Real.log 2 * centered n s k =
      (Real.log (k.centralBinom:ℝ) - k * Real.log 4)/(2*Real.sqrt n) := by
    unfold logStatistic centered
    rw [Real.log_four_eq]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hn'.le]
    ring
  rw [dist_comm, Real.dist_eq, he, abs_div, abs_of_pos (by positivity : 0 < 2*Real.sqrt n)]
  exact div_le_div_of_nonneg_right (log_dimension_bound hk) (by positivity)

theorem log_limit {O : ∀ n, Mat n} (hs : 2 ≤ s) (hp : p.Coprime s)
    (h : ∀ n, ∃ H A B τ, Homogeneous n s p (O n) H A B τ) :
    Tendsto (fun n => lineLaw (fun i => logStatistic n s (multiplicity (O n) s p i))) atTop
      (𝓝 (⟨gaussianReal 0 (scaledVariance s), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have hl := level_limit hs hp O (Eventually.of_forall fun n => by
    obtain ⟨H,A,B,τ,g⟩ := h n
    exact ⟨H,A,B,τ,g,g.variations hs hp⟩)
  let x := fun n i => centered n s (level (O n) s p i)
  change Tendsto (fun n => lineLaw (x n)) _ _ at hl
  have ha := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl
    (by fun_prop : Continuous (Real.log 2 * ·))
  have he : ProbabilityMeasure.map (⟨gaussianReal 0 (Fibres.variance s), inferInstance⟩ : ProbabilityMeasure ℝ)
      (Real.log 2 * ·) = ⟨gaussianReal 0 (scaledVariance s), inferInstance⟩ := by
    apply Subtype.ext
    change (gaussianReal 0 (Fibres.variance s)).map (Real.log 2 * ·) = _
    rw [gaussianReal_map_const_mul, mul_zero]
    rfl
  simp only [lineLaw_scale, he] at ha
  refine lineLaw_tendsto ha logError_tendsto ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn i
  obtain ⟨H,A,B,τ,g⟩ := h n
  obtain ⟨_,_,hd,_⟩ := frame_count g hn hs hp
  have hk : level (O n) s p i ≤ n := by
    apply Nat.centralBinom_strictMono.le_iff_le.mp
    rw [hd, Nat.centralBinom_eq_two_mul_choose, ← sector_card]
    unfold Specialize.multiplicity
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [← hd i]
  exact logStatistic_dist hn hs hk

end XXZ.Paper93B.Fluct

