import AnnalsGibbs.ClaudeTBAWrong
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
(5.2) of 09_segments.tex, convergence of the potentials: if m_L → m weakly on the compactified rapidity space, then
V_L → V in L¹ on bounded sets.  The logarithm is replaced by ½ log(|φ(w-w')|² + ε²), for which weak convergence and
dominated convergence suffice; the error is at most 2 √(ε/|x-x'|) and hence small in L¹ uniformly in the source w'.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim

/-! ### Kernels approximated uniformly in the source -/

section General
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {lam : Measure X} [IsFiniteMeasure lam]
  {k : X → Y → ℝ} {kr : ℕ → X → Y → ℝ} {η : ℕ → ℝ≥0∞} {B : ℕ → ℝ}

theorem meas_pot (hk : Measurable fun p : X × Y => k p.1 p.2) (ν : Measure Y) [IsFiniteMeasure ν] :
    Measurable fun x => ∫ p, k x p ∂ν := hk.stronglyMeasurable.integral_prod_right.measurable

/-- The error of the approximation after integration over the source. -/
theorem pot_err (hk : Measurable fun p : X × Y => k p.1 p.2) (hkr : ∀ n, Measurable fun p : X × Y => kr n p.1 p.2)
    (hb : ∀ n, ∀ᵐ x ∂lam, ∀ p, |kr n x p| ≤ B n) (he : ∀ n p, ∫⁻ x, ENNReal.ofReal |k x p - kr n x p| ∂lam ≤ η n)
    {n : ℕ} (hn : η n ≠ ⊤) (ν : Measure Y) [IsFiniteMeasure ν] :
    (∀ᵐ x ∂lam, Integrable (k x) ν) ∧
      ∫⁻ x, ENNReal.ofReal |∫ p, k x p ∂ν - ∫ p, kr n x p ∂ν| ∂lam ≤ η n * ν univ := by
  have hd : Measurable fun p : X × Y => ENNReal.ofReal |k p.1 p.2 - kr n p.1 p.2| :=
    (continuous_abs.measurable.comp (hk.sub (hkr n))).ennreal_ofReal
  have h1 : ∫⁻ x, ∫⁻ p, ENNReal.ofReal |k x p - kr n x p| ∂ν ∂lam ≤ η n * ν univ := by
    rw [lintegral_lintegral_swap hd.aemeasurable]
    calc ∫⁻ p, ∫⁻ x, ENNReal.ofReal |k x p - kr n x p| ∂lam ∂ν ≤ ∫⁻ _, η n ∂ν := lintegral_mono fun p => he n p
      _ = _ := by rw [lintegral_const]
  have h2 : ∀ᵐ x ∂lam, ∫⁻ p, ENNReal.ofReal |k x p - kr n x p| ∂ν < ⊤ :=
    ae_lt_top hd.lintegral_prod_right' (h1.trans_lt (ENNReal.mul_lt_top hn.lt_top (measure_lt_top _ _))).ne
  have mk : ∀ x, Measurable (k x) := fun x => hk.comp measurable_prodMk_left
  have mkr : ∀ x, Measurable (kr n x) := fun x => (hkr n).comp measurable_prodMk_left
  have h3 : ∀ᵐ x ∂lam, Integrable (fun p => k x p - kr n x p) ν ∧ Integrable (kr n x) ν := by
    filter_upwards [h2, hb n] with x hx hbx
    refine ⟨⟨((mk x).sub (mkr x)).aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_norm]; exact hx
    · exact Integrable.of_bound (mkr x).aestronglyMeasurable (B n) (Eventually.of_forall fun p => hbx p)
  refine ⟨?_, le_trans (lintegral_mono_ae ?_) h1⟩
  · filter_upwards [h3] with x hx
    have := hx.1.add hx.2
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp
  · filter_upwards [h3] with x hx
    have hi : Integrable (k x) ν := by
      have := hx.1.add hx.2
      refine this.congr (Eventually.of_forall fun p => ?_)
      simp
    rw [← integral_sub hi hx.2]
    calc ENNReal.ofReal |∫ p, (k x p - kr n x p) ∂ν| ≤ ENNReal.ofReal (∫ p, |k x p - kr n x p| ∂ν) :=
          ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
      _ = ∫⁻ p, ENNReal.ofReal |k x p - kr n x p| ∂ν :=
          ofReal_integral_eq_lintegral_ofReal hx.1.abs (Eventually.of_forall fun _ => abs_nonneg _)

/-- L¹ convergence of the potentials from convergence for the regularized kernels. -/
theorem pot_tendsto {m : ℕ → Measure Y} {m₀ : Measure Y} [∀ L, IsFiniteMeasure (m L)] [IsFiniteMeasure m₀] {C₀ : ℝ≥0∞}
    (hC₀ : C₀ ≠ ⊤) (hm : ∀ L, m L univ ≤ C₀) (hm₀ : m₀ univ ≤ C₀)
    (hk : Measurable fun p : X × Y => k p.1 p.2) (hkr : ∀ n, Measurable fun p : X × Y => kr n p.1 p.2)
    (hb : ∀ n, ∀ᵐ x ∂lam, ∀ p, |kr n x p| ≤ B n) (he : ∀ n p, ∫⁻ x, ENNReal.ofReal |k x p - kr n x p| ∂lam ≤ η n)
    (hn : ∀ n, η n ≠ ⊤) (hη : Tendsto η atTop (𝓝 0))
    (hc : ∀ n, ∀ᵐ x ∂lam, Tendsto (fun L => ∫ p, kr n x p ∂(m L)) atTop (𝓝 (∫ p, kr n x p ∂m₀))) :
    Tendsto (fun L => ∫⁻ x, ENNReal.ofReal |∫ p, k x p ∂(m L) - ∫ p, k x p ∂m₀| ∂lam) atTop (𝓝 0) := by
  -- the regularized potentials
  have h1 : ∀ n, Tendsto (fun L => ∫⁻ x, ENNReal.ofReal |∫ p, kr n x p ∂(m L) - ∫ p, kr n x p ∂m₀| ∂lam) atTop (𝓝 0) := by
    intro n
    have h2 := tendsto_lintegral_of_dominated_convergence' (μ := lam)
      (F := fun L x => ENNReal.ofReal |∫ p, kr n x p ∂(m L) - ∫ p, kr n x p ∂m₀|) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (|B n| * C₀.toReal + |B n| * C₀.toReal)) ?_ ?_ ?_ ?_
    · simpa using h2
    · intro L
      exact (continuous_abs.measurable.comp ((meas_pot (hkr n) (m L)).sub (meas_pot (hkr n) m₀))).ennreal_ofReal.aemeasurable
    · intro L
      filter_upwards [hb n] with x hx
      have h3 : ∀ (ν : Measure Y) [IsFiniteMeasure ν], ν univ ≤ C₀ → |∫ p, kr n x p ∂ν| ≤ |B n| * C₀.toReal := by
        intro ν _ hν
        have h4 := norm_integral_le_of_norm_le_const (μ := ν) (f := kr n x) (C := |B n|)
          (Eventually.of_forall fun p => (hx p).trans (le_abs_self _))
        refine h4.trans ?_
        gcongr
        exact ENNReal.toReal_mono hC₀ hν
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (h3 _ (hm L)) (h3 _ hm₀)))
    · rw [lintegral_const]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
    · filter_upwards [hc n] with x hx
      have h3 : Tendsto (fun L => |∫ p, kr n x p ∂(m L) - ∫ p, kr n x p ∂m₀|) atTop (𝓝 0) := by
        have := (hx.sub_const (∫ p, kr n x p ∂m₀)).abs
        simpa using this
      have := ENNReal.tendsto_ofReal h3
      simpa using this
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  have h2 : Tendsto (fun n => η n * C₀) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := C₀) hη (Or.inr hC₀)
    simpa using this
  obtain ⟨n, h3⟩ := ((ENNReal.tendsto_nhds_zero.1 h2) (ε/3) hε3).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (h1 n)) (ε/3) hε3] with L hL
  have e1 := (pot_err hk hkr hb he (hn n) (m L)).2.trans (le_trans (by gcongr; exact hm L) h3)
  have e2 := (pot_err hk hkr hb he (hn n) m₀).2.trans (le_trans (by gcongr) h3)
  have mp : ∀ (ν : Measure Y) [IsFiniteMeasure ν], Measurable fun x => ENNReal.ofReal |∫ p, k x p ∂ν - ∫ p, kr n x p ∂ν| :=
    fun ν _ => (continuous_abs.measurable.comp ((meas_pot hk ν).sub (meas_pot (hkr n) ν))).ennreal_ofReal
  have mr : Measurable fun x => ENNReal.ofReal |∫ p, kr n x p ∂(m L) - ∫ p, kr n x p ∂m₀| :=
    (continuous_abs.measurable.comp ((meas_pot (hkr n) (m L)).sub (meas_pot (hkr n) m₀))).ennreal_ofReal
  have mm : Measurable fun x => ENNReal.ofReal |∫ p, k x p ∂(m L) - ∫ p, kr n x p ∂(m L)| +
      ENNReal.ofReal |∫ p, kr n x p ∂(m L) - ∫ p, kr n x p ∂m₀| := (mp (m L)).add mr
  calc ∫⁻ x, ENNReal.ofReal |∫ p, k x p ∂(m L) - ∫ p, k x p ∂m₀| ∂lam
      ≤ ∫⁻ x, (ENNReal.ofReal |∫ p, k x p ∂(m L) - ∫ p, kr n x p ∂(m L)| +
          ENNReal.ofReal |∫ p, kr n x p ∂(m L) - ∫ p, kr n x p ∂m₀| +
          ENNReal.ofReal |∫ p, k x p ∂m₀ - ∫ p, kr n x p ∂m₀|) ∂lam := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have a1 := abs_sub_le (∫ p, k x p ∂(m L)) (∫ p, kr n x p ∂(m L)) (∫ p, k x p ∂m₀)
        have a2 := abs_sub_le (∫ p, kr n x p ∂(m L)) (∫ p, kr n x p ∂m₀) (∫ p, k x p ∂m₀)
        rw [abs_sub_comm (∫ p, kr n x p ∂m₀) (∫ p, k x p ∂m₀)] at a2
        linarith
    _ = ∫⁻ x, ENNReal.ofReal |∫ p, k x p ∂(m L) - ∫ p, kr n x p ∂(m L)| ∂lam +
          ∫⁻ x, ENNReal.ofReal |∫ p, kr n x p ∂(m L) - ∫ p, kr n x p ∂m₀| ∂lam +
          ∫⁻ x, ENNReal.ofReal |∫ p, k x p ∂m₀ - ∫ p, kr n x p ∂m₀| ∂lam := by
        rw [lintegral_add_left mm, lintegral_add_left (mp (m L))]
    _ ≤ ε/3 + ε/3 + ε/3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

end General

/-! ### The error of the regularized logarithm -/

/-- ½ log(1 + (ε/s)²) ≤ 2 √(ε/s). -/
theorem log_err {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 < s) : Real.log (1 + (ε/s)^2) / 2 ≤ 2 * √(ε/s) := by
  set r := √(ε/s) with hr
  have h0 : 0 ≤ ε/s := div_nonneg hε hs.le
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h1 : (ε/s)^2 = r^4 := by
    have : r^2 = ε/s := Real.sq_sqrt h0
    calc (ε/s)^2 = (r^2)^2 := by rw [this]
      _ = r^4 := by ring
  have h2 : Real.log (1 + r^4) ≤ Real.log ((1 + r)^4) := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith [pow_nonneg hr0 3, pow_nonneg hr0 2]
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)
  rw [Real.log_pow] at h2
  rw [h1]
  push_cast at h2
  linarith

/-- For d ≥ s > 0: |½ log(d²) - ½ log(d² + ε²)| ≤ 2 √(ε/s), up to the same normalization. -/
theorem log_reg_err {ε s d c : ℝ} (hε : 0 ≤ ε) (hs : 0 < s) (hd : s ≤ d) (hc : 0 < c) :
    |Real.log (d / c) - Real.log ((d^2 + ε^2) / c^2) / 2| ≤ 2 * √(ε/s) := by
  have hd0 : 0 < d := hs.trans_le hd
  have h1 : Real.log ((d^2 + ε^2) / c^2) / 2 = Real.log (d/c) + Real.log (1 + (ε/d)^2) / 2 := by
    have : (d^2 + ε^2) / c^2 = (d/c)^2 * (1 + (ε/d)^2) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h2 : 0 ≤ Real.log (1 + (ε/d)^2) := Real.log_nonneg (by nlinarith [sq_nonneg (ε/d)])
  rw [h1, sub_add_cancel_left, abs_neg, abs_of_nonneg (by linarith)]
  refine (log_err hε hd0).trans ?_
  have : ε/d ≤ ε/s := by gcongr
  gcongr

/-- |s|^{-1/2} near zero. -/
def sqi (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (if |s| ≤ 1 then |s| ^ (-(1/2) : ℝ) else 0)

theorem meas_sqi : Measurable sqi := by
  unfold sqi
  refine Measurable.ennreal_ofReal (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) ?_ measurable_const)
  exact continuous_abs.measurable.pow_const _

theorem lintegral_sqi : ∫⁻ s, sqi s ≠ ⊤ := by
  have h2 : IntervalIntegrable (fun s : ℝ => |s| ^ (-(1/2) : ℝ)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1/2)) (by norm_num)).congr ?_
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    change s ^ (-(1/2) : ℝ) = |s| ^ (-(1/2) : ℝ)
    rw [abs_of_pos hs.1]
  have h3 : IntervalIntegrable (fun s : ℝ => |s| ^ (-(1/2) : ℝ)) volume (-1) 0 := by
    have := ((IntervalIntegrable.iff_comp_neg (by simp)).1 h2).symm
    simpa only [abs_neg, neg_zero] using this
  have h4 : IntegrableOn (fun s : ℝ => |s| ^ (-(1/2) : ℝ)) (Icc (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 (h3.trans h2)
  have h5 := ((integrable_indicator_iff measurableSet_Icc).2 h4).lintegral_lt_top
  refine (lt_of_le_of_lt (lintegral_mono fun s => ?_) h5).ne
  unfold sqi
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  by_cases h : |s| ≤ 1
  · rw [indicator_of_mem (abs_le.1 h)]; simp [h]
  · rw [indicator_of_notMem fun h' => h (abs_le.2 h')]; simp [h]

/-- 2 √(ε/|s|) ≤ 2 √ε (|s|^{-1/2} 1_{|s| ≤ 1} + 1). -/
theorem err_le_sqi {ε s : ℝ} (hε : 0 ≤ ε) (hs : s ≠ 0) :
    ENNReal.ofReal (2 * √(ε/|s|)) ≤ ENNReal.ofReal (2 * √ε) * (sqi s + 1) := by
  have h0 : 0 < |s| := abs_pos.2 hs
  have e : 2 * √(ε/|s|) = 2 * √ε * |s| ^ (-(1/2) : ℝ) := by
    rw [Real.sqrt_div hε, Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow]; ring
  rw [e, ENNReal.ofReal_mul (by positivity)]
  gcongr
  unfold sqi
  by_cases h : |s| ≤ 1
  · simp only [h, ite_true]; exact le_self_add
  · simp only [h, ite_false, ENNReal.ofReal_zero, zero_add]
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (not_le.1 h).le (by norm_num)

/-- Uniform error on an interval. -/
theorem err_interval {ε : ℝ} (hε : 0 ≤ ε) (R x' : ℝ) :
    ∫⁻ x in Icc (-R) R, ENNReal.ofReal (2 * √(ε/|x - x'|)) ≤ ENNReal.ofReal (2 * √ε) * ((∫⁻ s, sqi s) + ENNReal.ofReal (2*R)) := by
  have h0 : ∀ᵐ x : ℝ, x ≠ x' := Measure.ae_ne volume x'
  calc ∫⁻ x in Icc (-R) R, ENNReal.ofReal (2 * √(ε/|x - x'|))
      ≤ ∫⁻ x in Icc (-R) R, ENNReal.ofReal (2 * √ε) * (sqi (x - x') + 1) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [h0] with x hx
        exact err_le_sqi hε (sub_ne_zero.2 hx)
    _ = ENNReal.ofReal (2 * √ε) * ((∫⁻ x in Icc (-R) R, sqi (x - x')) + ENNReal.ofReal (2*R)) := by
        have hm : Measurable fun x => sqi (x - x') := meas_sqi.comp (measurable_id.sub_const x')
        rw [lintegral_const_mul _ (hm.add_const 1), lintegral_add_left hm, setLIntegral_one, Real.volume_Icc]
        congr 3; ring
    _ ≤ _ := by
        have h1 : ∫⁻ x in Icc (-R) R, sqi (x - x') ≤ ∫⁻ s, sqi s :=
          (setLIntegral_le_lintegral _ _).trans_eq (lintegral_sub_right_eq_self sqi x')
        exact mul_le_mul' le_rfl (add_le_add h1 le_rfl)

/-! ### The plane -/

open scoped LogQuad

theorem meas_elim {X : Type*} [MeasurableSpace X] {a : X → ℝ} {b : X × ℂ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun q : X × OnePoint ℂ => q.2.elim (a q.1) (fun w => b (q.1, w)) := by
  classical
  have h1 : Measurable fun p : OnePoint ℂ => p.elim (0:ℂ) id := by
    intro s hs
    have h2 : (fun p : OnePoint ℂ => p.elim (0:ℂ) id) ⁻¹' s =
        ((↑) : ℂ → OnePoint ℂ) '' s ∪ {p | p = OnePoint.infty ∧ (0:ℂ) ∈ s} := by
      ext p
      induction p using OnePoint.rec with
      | infty => simp
      | coe w => simp
    rw [h2]
    refine (LogQuad.coe_embedding.measurableSet_image.2 hs).union ?_
    by_cases h : (0:ℂ) ∈ s
    · simp only [h, and_true]; exact measurableSet_singleton _
    · simp only [h, and_false]; exact MeasurableSet.empty
  have h2 : (fun q : X × OnePoint ℂ => q.2.elim (a q.1) (fun w => b (q.1, w))) =
      fun q => if q.2 = OnePoint.infty then a q.1 else b (q.1, q.2.elim (0:ℂ) id) := by
    ext ⟨x, p⟩
    induction p using OnePoint.rec with
    | infty => simp
    | coe w => simp
  rw [h2]
  exact Measurable.ite (measurable_snd (measurableSet_singleton _)) (ha.comp measurable_fst)
    (hb.comp (measurable_fst.prodMk (h1.comp measurable_snd)))

theorem meas_elim₀ {X : Type*} [MeasurableSpace X] {f : X → ℂ → ℝ} (hf : Measurable fun q : X × ℂ => f q.1 q.2) :
    Measurable fun q : X × OnePoint ℂ => q.2.elim (0:ℝ) (f q.1) :=
  meas_elim (a := fun _ => (0:ℝ)) (b := fun q => f q.1 q.2) measurable_const hf

/-- ½ log ((|w-w'|² + ε²)/4) - log ((1+|w'|)/2) = ½ log ((|w-w'|² + ε²)/(1+|w'|)²). -/
def kerR (ε : ℝ) (w w' : ℂ) : ℝ := Real.log ((‖w - w'‖^2 + ε^2) / (1 + ‖w'‖)^2) / 2

theorem kerR_meas (ε : ℝ) : Measurable fun p : ℂ × ℂ => kerR ε p.1 p.2 := by unfold kerR; fun_prop

theorem kerR_bound {ε R : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ R) (w' : ℂ) :
    |kerR ε w w'| ≤ Real.log ((1 + R)/ε + 1) := by
  have a0 := norm_nonneg w
  have a1 := norm_nonneg w'
  have a2 := norm_nonneg (w - w')
  have hR : 0 ≤ R := a0.trans hw
  have hp : 0 < ‖w - w'‖^2 + ε^2 := by positivity
  set A := (1 + R)/ε + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; linarith [show 0 ≤ (1+R)/ε by positivity]
  have hA2 : 1 + R ≤ A := by
    have : 1 + R ≤ (1+R)/ε := by rw [le_div_iff₀ h0]; nlinarith
    linarith
  unfold kerR
  have up : (‖w - w'‖^2 + ε^2) / (1 + ‖w'‖)^2 ≤ A^2 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : ‖w - w'‖ ≤ ‖w‖ + ‖w'‖ := norm_sub_le _ _
    have h3 : ‖w - w'‖^2 + ε^2 ≤ (1 + ‖w‖ + ‖w'‖)^2 := by nlinarith
    have h4 : 1 + ‖w‖ + ‖w'‖ ≤ A * (1 + ‖w'‖) := by nlinarith
    calc _ ≤ (1 + ‖w‖ + ‖w'‖)^2 := h3
      _ ≤ (A * (1 + ‖w'‖))^2 := by gcongr
      _ = _ := by ring
  have lo : (A^2)⁻¹ ≤ (‖w - w'‖^2 + ε^2) / (1 + ‖w'‖)^2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h2 : ‖w'‖ ≤ ‖w‖ + ‖w - w'‖ := by
      have := norm_sub_le w (w - w')
      rwa [sub_sub_cancel] at this
    set s := √(‖w - w'‖^2 + ε^2) with hs
    have hs2 : s^2 = ‖w - w'‖^2 + ε^2 := Real.sq_sqrt hp.le
    have s1 : ‖w - w'‖ ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
    have s2 : ε ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
    have h3 : 1 + ‖w'‖ ≤ A * s := by
      have h4 : (1 + R)/ε * ε = 1 + R := by field_simp
      have h5 : 0 ≤ (1+R)/ε := by positivity
      calc 1 + ‖w'‖ ≤ (1 + R) + ‖w - w'‖ := by linarith
        _ ≤ (1+R)/ε * s + s := by nlinarith
        _ = A * s := by rw [hA]; ring
    rw [← hs2]
    calc (1 + ‖w'‖)^2 ≤ (A * s)^2 := by gcongr
      _ = _ := by ring
  have l1 := Real.log_le_log (by positivity) up
  have l2 := Real.log_le_log (by positivity) lo
  rw [Real.log_inv] at l2
  rw [Real.log_pow] at l1 l2
  push_cast at l1 l2
  rw [abs_le]; constructor <;> linarith

/-- The regularized kernel is continuous on the sphere, with the value zero at infinity. -/
theorem kerR_cont {ε : ℝ} (h0 : 0 < ε) (w : ℂ) : Continuous fun p : OnePoint ℂ => p.elim (0:ℝ) (kerR ε w) := by
  rw [OnePoint.continuous_iff]
  constructor
  · simp only [OnePoint.elim_infty, OnePoint.elim_some]
    rw [coclosedCompact_eq_cocompact]
    have hn : Tendsto (fun w' : ℂ => 1 + ‖w'‖) (cocompact ℂ) atTop := tendsto_atTop_add_const_left _ _ tendsto_norm_cocompact_atTop
    have hi : Tendsto (fun w' : ℂ => (1 + ‖w'‖)⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_inv_atTop_zero.comp hn
    have h1 : Tendsto (fun w' : ℂ => ‖w - w'‖ / (1 + ‖w'‖)) (cocompact ℂ) (𝓝 1) := by
      have h2 : Tendsto (fun w' : ℂ => 1 - (1 + ‖w‖) * (1 + ‖w'‖)⁻¹) (cocompact ℂ) (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1:ℝ))).sub (hi.const_mul (1 + ‖w‖))
        simpa using this
      have h3 : Tendsto (fun w' : ℂ => 1 + ‖w‖ * (1 + ‖w'‖)⁻¹) (cocompact ℂ) (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1:ℝ))).add (hi.const_mul ‖w‖)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h3 (fun w' => ?_) (fun w' => ?_)
      · have a1 := norm_nonneg w'
        have h4 : ‖w'‖ - ‖w‖ ≤ ‖w - w'‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        change 1 - (1 + ‖w‖) * (1 + ‖w'‖)⁻¹ ≤ ‖w - w'‖ / (1 + ‖w'‖)
        rw [le_div_iff₀ (by positivity), sub_mul, mul_assoc, inv_mul_cancel₀ (by positivity)]
        linarith
      · have a1 := norm_nonneg w'
        have a0 := norm_nonneg w
        have h4 := norm_sub_le w w'
        change ‖w - w'‖ / (1 + ‖w'‖) ≤ 1 + ‖w‖ * (1 + ‖w'‖)⁻¹
        rw [div_le_iff₀ (by positivity), add_mul, mul_assoc, inv_mul_cancel₀ (by positivity)]
        linarith
    have h5 : Tendsto (fun w' : ℂ => (‖w - w'‖ / (1 + ‖w'‖))^2 + ε^2 * ((1 + ‖w'‖)⁻¹)^2) (cocompact ℂ) (𝓝 1) := by
      have := (h1.pow 2).add ((hi.pow 2).const_mul (ε^2))
      simpa using this
    have h6 : Tendsto (fun w' : ℂ => Real.log ((‖w - w'‖ / (1 + ‖w'‖))^2 + ε^2 * ((1 + ‖w'‖)⁻¹)^2) / 2) (cocompact ℂ) (𝓝 0) := by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h5).div_const 2
      simpa using this
    refine h6.congr fun w' => ?_
    unfold kerR
    congr 2
    have a1 := norm_nonneg w'
    field_simp
  · simp only [OnePoint.elim_some]
    unfold kerR
    have h1 : ∀ w' : ℂ, 0 < (1 + ‖w'‖)^2 := fun w' => by positivity
    have h2 : ∀ w' : ℂ, 0 < ‖w - w'‖^2 + ε^2 := fun w' => by positivity
    exact (((by fun_prop : Continuous fun w' : ℂ => ‖w - w'‖^2 + ε^2).div (by fun_prop : Continuous fun w' : ℂ => (1 + ‖w'‖)^2)
      fun w' => (h1 w').ne').log fun w' => (div_pos (h2 w') (h1 w')).ne').div_const 2

/-- The kernel 𝓛(w,w') and the regularized kernel at distance |Re w - Re w'| > 0. -/
theorem ker_sub_kerR {ε : ℝ} (hε : 0 ≤ ε) {w w' : ℂ} (h : w.re ≠ w'.re) :
    |LogQuad.ker w w' - kerR ε w w'| ≤ 2 * √(ε/|w.re - w'.re|) := by
  have h1 : |w.re - w'.re| ≤ ‖w - w'‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : 0 < |w.re - w'.re| := abs_pos.2 (sub_ne_zero.2 h)
  have h3 : 0 < 1 + ‖w'‖ := by positivity
  have h4 : LogQuad.ker w w' = Real.log (‖w - w'‖ / (1 + ‖w'‖)) := by
    unfold LogQuad.ker
    rw [← Real.log_div (norm_ne_zero_iff.2 (div_ne_zero (norm_pos_iff.1 (h2.trans_le h1)) two_ne_zero)) (by positivity), norm_div]
    congr 1
    simp only [Complex.norm_ofNat]
    field_simp
  rw [h4]
  exact log_reg_err hε h2 h1 h3

/-- The approximation at step n: ε = 1/(n+1). -/
def eps (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
theorem eps_le (n : ℕ) : eps n ≤ 1 := by
  unfold eps; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
theorem eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The uniform error for a source on the line, tending to zero. -/
def etaL (R : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * √(eps n)) * ((∫⁻ s, sqi s) + ENNReal.ofReal (2*R)) * ENNReal.ofReal (2*R)

theorem etaL_ne (R : ℝ) (n : ℕ) : etaL R n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨lintegral_sqi, ENNReal.ofReal_ne_top⟩))
    ENNReal.ofReal_ne_top

theorem etaL_lim (R : ℝ) : Tendsto (etaL R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (2 * √(eps n))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => 2 * √(eps n)) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp eps_lim).const_mul 2
      simpa using this
    simpa using ENNReal.tendsto_ofReal h2
  have h3 := ENNReal.Tendsto.mul_const (b := (∫⁻ s, sqi s) + ENNReal.ofReal (2*R)) h1
    (Or.inr (ENNReal.add_ne_top.2 ⟨lintegral_sqi, ENNReal.ofReal_ne_top⟩))
  have h4 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (2*R)) h3 (Or.inr ENNReal.ofReal_ne_top)
  simp only [zero_mul] at h4
  exact h4

#print axioms pot_tendsto
#print axioms err_interval
#print axioms kerR_cont
#print axioms ker_sub_kerR

end XXZ.AnnalsGibbs.TBA.Lim
