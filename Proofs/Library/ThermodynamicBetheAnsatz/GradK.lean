import AnnalsGibbs.ClaudeTBAPotK
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
(5.2) of 09_segments.tex in L^p: abstract part.  Let the kernel k(x,y) be approximated by bounded kernels in L^p(dx), uniformly
in the source y.  Then the integral of k against a finite measure converges absolutely for almost every x and is in L^p, and it
depends continuously in L^p on the measure as soon as this holds pointwise for the bounded kernels.
Convergence in L^p on bounded sets is stable under converging translations.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim.Grad

section General
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {p : ℝ}

theorem add_pow_le (hp : 1 ≤ p) (a b : ℝ≥0∞) : (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow a b hp).trans ?_
  gcongr
  · norm_num
  · linarith

theorem two_pow_ne : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero (by simp) (by simp)

/-- |a - c|^p ≤ 2^p (|a - b|^p + |b - c|^p). -/
theorem sub_pow_le (hp : 1 ≤ p) (a b c : ℝ) : ENNReal.ofReal |a - c| ^ p ≤
    2 ^ p * (ENNReal.ofReal |a - b| ^ p + ENNReal.ofReal |b - c| ^ p) := by
  refine le_trans ?_ (add_pow_le hp _ _)
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (abs_sub_le a b c)) (by linarith)

/-- |∫ f dν|^p ≤ ν(Y)^{p-1} ∫ |f|^p dν. -/
theorem jensen (hp : 1 ≤ p) (ν : Measure Y) {f : Y → ℝ} (hf : AEMeasurable f ν) :
    ENNReal.ofReal |∫ y, f y ∂ν| ^ p ≤ ν univ ^ (p - 1) * ∫⁻ y, ENNReal.ofReal |f y| ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have h1 := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := ν) one_pos hp hf.aestronglyMeasurable
  have h2 : ENNReal.ofReal |∫ y, f y ∂ν| ≤ eLpNorm' f 1 ν := by
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    unfold eLpNorm'
    simp
  refine (ENNReal.rpow_le_rpow (h2.trans h1) hp0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_comm]
  unfold eLpNorm'
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  congr 2
  · field_simp
  · funext y; rw [Real.eNorm_eq_ofReal_abs]

theorem meas_pow {f : X → ℝ} (hf : Measurable f) : Measurable fun x => ENNReal.ofReal |f x| ^ p :=
  (continuous_abs.measurable.comp hf).ennreal_ofReal.pow_const p

variable {lam : Measure X} {k : X → Y → ℝ}

/-- The integral of a kernel against a finite measure in L^p. -/
theorem pot_Lp [SFinite lam] (hp : 1 ≤ p) (hk : Measurable fun q : X × Y => k q.1 q.2) {M : ℝ≥0∞}
    (hM : ∀ y, ∫⁻ x, ENNReal.ofReal |k x y| ^ p ∂lam ≤ M) (ν : Measure Y) [IsFiniteMeasure ν] :
    ∫⁻ x, ENNReal.ofReal |∫ y, k x y ∂ν| ^ p ∂lam ≤ ν univ ^ (p - 1) * (M * ν univ) := by
  have mk : ∀ x, Measurable (k x) := fun x => hk.comp measurable_prodMk_left
  calc ∫⁻ x, ENNReal.ofReal |∫ y, k x y ∂ν| ^ p ∂lam
      ≤ ∫⁻ x, ν univ ^ (p - 1) * ∫⁻ y, ENNReal.ofReal |k x y| ^ p ∂ν ∂lam :=
        lintegral_mono fun x => jensen hp ν (mk x).aemeasurable
    _ = ν univ ^ (p - 1) * ∫⁻ y, ∫⁻ x, ENNReal.ofReal |k x y| ^ p ∂lam ∂ν := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _)),
          lintegral_lintegral_swap (meas_pow hk).aemeasurable]
    _ ≤ ν univ ^ (p - 1) * (M * ν univ) := by
        gcongr
        exact (lintegral_mono hM).trans_eq (lintegral_const _)

theorem pot_Lp_ne {ν : Measure Y} [IsFiniteMeasure ν] (hp : 1 ≤ p) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ν univ ^ (p - 1) * (M * ν univ) ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _))
    (ENNReal.mul_ne_top hM (measure_ne_top _ _))

/-- The integral of a kernel against a finite measure converges absolutely at almost every point. -/
theorem int_ae [SFinite lam] (hp : 1 ≤ p) (hk : Measurable fun q : X × Y => k q.1 q.2) {M : ℝ≥0∞} (hM' : M ≠ ⊤)
    (hM : ∀ y, ∫⁻ x, ENNReal.ofReal |k x y| ^ p ∂lam ≤ M) (ν : Measure Y) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂lam, Integrable (k x) ν := by
  have h1 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal |k x y| ^ p ∂ν ∂lam ≤ M * ν univ := by
    rw [lintegral_lintegral_swap (meas_pow hk).aemeasurable]
    exact (lintegral_mono hM).trans_eq (lintegral_const _)
  have h2 : ∀ᵐ x ∂lam, ∫⁻ y, ENNReal.ofReal |k x y| ^ p ∂ν < ⊤ :=
    ae_lt_top (meas_pow hk).lintegral_prod_right' (h1.trans_lt (ENNReal.mul_lt_top hM'.lt_top (measure_lt_top _ _))).ne
  filter_upwards [h2] with x hx
  refine ⟨(hk.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) (show ∫⁻ y, (1 + ENNReal.ofReal |k x y| ^ p) ∂ν < ⊤ from ?_)
  · rw [Real.norm_eq_abs]
    rcases le_total (ENNReal.ofReal |k x y|) 1 with h | h
    · exact h.trans le_self_add
    · refine le_trans ?_ le_add_self
      conv_lhs => rw [← ENNReal.rpow_one (ENNReal.ofReal |k x y|)]
      exact ENNReal.rpow_le_rpow_of_exponent_le h hp
  · rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
    exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, hx⟩

end General

/-! ### Approximation by bounded kernels -/

section Approx
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {p : ℝ}

/-- The kernel k is approximated by the bounded kernels kr n in L^p, uniformly in the source. -/
structure Appr (lam : Measure X) (p : ℝ) (k : X → Y → ℝ) (kr : ℕ → X → Y → ℝ) (B : ℕ → ℝ) (η : ℕ → ℝ≥0∞) : Prop where
  meas : Measurable fun q : X × Y => k q.1 q.2
  measr : ∀ n, Measurable fun q : X × Y => kr n q.1 q.2
  bdd : ∀ n, ∀ᵐ x ∂lam, ∀ y, |kr n x y| ≤ B n
  err : ∀ n y, ∫⁻ x, ENNReal.ofReal |k x y - kr n x y| ^ p ∂lam ≤ η n
  fin : ∀ n, η n ≠ ⊤
  lim : Tendsto η atTop (𝓝 0)

variable {lam : Measure X} [IsFiniteMeasure lam] {k : X → Y → ℝ} {kr : ℕ → X → Y → ℝ} {B : ℕ → ℝ} {η : ℕ → ℝ≥0∞}

/-- The L^p norm of an approximated kernel is bounded uniformly in the source. -/
theorem Appr.unif (h : Appr lam p k kr B η) (hp : 1 ≤ p) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ y, ∫⁻ x, ENNReal.ofReal |k x y| ^ p ∂lam ≤ M := by
  refine ⟨2 ^ p * (η 0 + ENNReal.ofReal (B 0) ^ p * lam univ), ?_, fun y => ?_⟩
  · refine ENNReal.mul_ne_top two_pow_ne (ENNReal.add_ne_top.2 ⟨h.fin 0, ENNReal.mul_ne_top ?_ (measure_ne_top _ _)⟩)
    exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  · have m1 : Measurable fun x => ENNReal.ofReal |k x y - kr 0 x y| ^ p :=
      meas_pow ((h.meas.comp measurable_prodMk_right).sub ((h.measr 0).comp measurable_prodMk_right))
    calc ∫⁻ x, ENNReal.ofReal |k x y| ^ p ∂lam
        ≤ ∫⁻ x, 2 ^ p * (ENNReal.ofReal |k x y - kr 0 x y| ^ p + ENNReal.ofReal (B 0) ^ p) ∂lam := by
          refine lintegral_mono_ae ?_
          filter_upwards [h.bdd 0] with x hx
          have h1 := sub_pow_le hp (k x y) (kr 0 x y) 0
          rw [sub_zero, sub_zero] at h1
          refine h1.trans ?_
          gcongr
          exact hx y
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ two_pow_ne, lintegral_add_left m1, lintegral_const]
          gcongr
          exact h.err 0 y

/-- **L^p convergence of the potentials** from convergence for the bounded kernels. -/
theorem Appr.tendsto (h : Appr lam p k kr B η) (hp : 1 ≤ p) {m : ℕ → Measure Y} {m₀ : Measure Y} [∀ L, IsFiniteMeasure (m L)]
    [IsFiniteMeasure m₀] {C₀ : ℝ≥0∞} (hC₀ : C₀ ≠ ⊤) (hm : ∀ L, m L univ ≤ C₀) (hm₀ : m₀ univ ≤ C₀)
    (hc : ∀ n, ∀ᵐ x ∂lam, Tendsto (fun L => ∫ y, kr n x y ∂(m L)) atTop (𝓝 (∫ y, kr n x y ∂m₀))) :
    Tendsto (fun L => ∫⁻ x, ENNReal.ofReal |∫ y, k x y ∂(m L) - ∫ y, k x y ∂m₀| ^ p ∂lam) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  -- the bounded kernels
  have h1 : ∀ n, Tendsto (fun L => ∫⁻ x, ENNReal.ofReal |∫ y, kr n x y ∂(m L) - ∫ y, kr n x y ∂m₀| ^ p ∂lam) atTop (𝓝 0) := by
    intro n
    have h2 := tendsto_lintegral_of_dominated_convergence' (μ := lam)
      (F := fun L x => ENNReal.ofReal |∫ y, kr n x y ∂(m L) - ∫ y, kr n x y ∂m₀| ^ p) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (|B n| * C₀.toReal + |B n| * C₀.toReal) ^ p) ?_ ?_ ?_ ?_
    · simpa using h2
    · intro L
      exact (meas_pow ((meas_pot (h.measr n) (m L)).sub (meas_pot (h.measr n) m₀))).aemeasurable
    · intro L
      filter_upwards [h.bdd n] with x hx
      have h3 : ∀ (ν : Measure Y) [IsFiniteMeasure ν], ν univ ≤ C₀ → |∫ y, kr n x y ∂ν| ≤ |B n| * C₀.toReal := by
        intro ν _ hν
        have h4 := norm_integral_le_of_norm_le_const (μ := ν) (f := kr n x) (C := |B n|)
          (Eventually.of_forall fun y => (hx y).trans (le_abs_self _))
        refine h4.trans ?_
        gcongr
        exact ENNReal.toReal_mono hC₀ hν
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (h3 _ (hm L)) (h3 _ hm₀)))) hp0.le
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) (measure_ne_top _ _)
    · filter_upwards [hc n] with x hx
      have h3 : Tendsto (fun L => |∫ y, kr n x y ∂(m L) - ∫ y, kr n x y ∂m₀|) atTop (𝓝 0) := by
        have := (hx.sub_const (∫ y, kr n x y ∂m₀)).abs
        simpa using this
      have h4 := (ENNReal.tendsto_ofReal h3).ennrpow_const p
      rwa [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0] at h4
  -- the errors
  have hd : ∀ n, Measurable fun q : X × Y => k q.1 q.2 - kr n q.1 q.2 := fun n => h.meas.sub (h.measr n)
  obtain ⟨M, hM, hM'⟩ := h.unif hp
  have e0 : ∀ n (ν : Measure Y) [IsFiniteMeasure ν], ν univ ≤ C₀ →
      ∫⁻ x, ENNReal.ofReal |∫ y, k x y ∂ν - ∫ y, kr n x y ∂ν| ^ p ∂lam ≤ C₀ ^ (p - 1) * (η n * C₀) := by
    intro n ν _ hν
    have h2 := pot_Lp hp (k := fun x y => k x y - kr n x y) (hd n) (h.err n) ν
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h2.trans ?_)
    · filter_upwards [int_ae hp h.meas hM hM' ν, h.bdd n] with x hx hb
      have hi : Integrable (kr n x) ν := Integrable.of_bound ((h.measr n).comp measurable_prodMk_left).aestronglyMeasurable (B n)
        (Eventually.of_forall fun y => hb y)
      rw [integral_sub hx hi]
    · gcongr
  have hK : (2 : ℝ≥0∞) ^ p * 2 ^ p ≠ ⊤ := ENNReal.mul_ne_top two_pow_ne two_pow_ne
  have h2 : Tendsto (fun n => 2 ^ p * 2 ^ p * (C₀ ^ (p - 1) * (η n * C₀))) atTop (𝓝 0) := by
    have a1 := ENNReal.Tendsto.mul_const (b := C₀) h.lim (Or.inr hC₀)
    have a2 := ENNReal.Tendsto.const_mul (a := C₀ ^ (p - 1)) a1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hC₀))
    have a3 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞) ^ p * 2 ^ p) a2 (Or.inr hK)
    simpa only [zero_mul, mul_zero] using a3
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨n, h3⟩ := ((ENNReal.tendsto_nhds_zero.1 h2) (ε/3) hε3).exists
  have h4 : Tendsto (fun L => 2 ^ p * 2 ^ p * ∫⁻ x, ENNReal.ofReal |∫ y, kr n x y ∂(m L) - ∫ y, kr n x y ∂m₀| ^ p ∂lam)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞) ^ p * 2 ^ p) (h1 n) (Or.inr hK)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h4) (ε/3) hε3] with L hL
  have e1 := e0 n (m L) (hm L)
  have e2 := e0 n m₀ hm₀
  have mp : ∀ (ν : Measure Y) [IsFiniteMeasure ν], Measurable fun x => ENNReal.ofReal |∫ y, k x y ∂ν - ∫ y, kr n x y ∂ν| ^ p :=
    fun ν _ => meas_pow ((meas_pot h.meas ν).sub (meas_pot (h.measr n) ν))
  have mr : Measurable fun x => ENNReal.ofReal |∫ y, kr n x y ∂(m L) - ∫ y, kr n x y ∂m₀| ^ p :=
    meas_pow ((meas_pot (h.measr n) (m L)).sub (meas_pot (h.measr n) m₀))
  calc ∫⁻ x, ENNReal.ofReal |∫ y, k x y ∂(m L) - ∫ y, k x y ∂m₀| ^ p ∂lam
      ≤ ∫⁻ x, 2 ^ p * 2 ^ p * (ENNReal.ofReal |∫ y, k x y ∂(m L) - ∫ y, kr n x y ∂(m L)| ^ p +
          (ENNReal.ofReal |∫ y, kr n x y ∂(m L) - ∫ y, kr n x y ∂m₀| ^ p +
          ENNReal.ofReal |∫ y, k x y ∂m₀ - ∫ y, kr n x y ∂m₀| ^ p)) ∂lam := by
        refine lintegral_mono fun x => ?_
        have a1 := sub_pow_le hp (∫ y, k x y ∂(m L)) (∫ y, kr n x y ∂(m L)) (∫ y, k x y ∂m₀)
        have a2 := sub_pow_le hp (∫ y, kr n x y ∂(m L)) (∫ y, kr n x y ∂m₀) (∫ y, k x y ∂m₀)
        rw [abs_sub_comm (∫ y, kr n x y ∂m₀) (∫ y, k x y ∂m₀)] at a2
        have one_le : (1 : ℝ≥0∞) ≤ 2 ^ p := ENNReal.one_le_rpow (by norm_num) hp0
        refine a1.trans ?_
        rw [mul_assoc]
        refine mul_le_mul' le_rfl ?_
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_left' one_le) a2
    _ = 2 ^ p * 2 ^ p * ∫⁻ x, ENNReal.ofReal |∫ y, k x y ∂(m L) - ∫ y, kr n x y ∂(m L)| ^ p ∂lam +
          (2 ^ p * 2 ^ p * ∫⁻ x, ENNReal.ofReal |∫ y, kr n x y ∂(m L) - ∫ y, kr n x y ∂m₀| ^ p ∂lam +
          2 ^ p * 2 ^ p * ∫⁻ x, ENNReal.ofReal |∫ y, k x y ∂m₀ - ∫ y, kr n x y ∂m₀| ^ p ∂lam) := by
        rw [lintegral_const_mul' _ _ hK, lintegral_add_left (mp (m L)), lintegral_add_left mr, mul_add, mul_add]
    _ ≤ ε/3 + (ε/3 + ε/3) := by
        refine add_le_add (le_trans (by gcongr) h3) (add_le_add hL (le_trans (by gcongr) h3))
    _ = ε := by rw [← add_assoc]; exact ENNReal.add_thirds ε

end Approx

/-! ### Converging translations -/

section Trans
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}

theorem eLp_eq (hp : 1 ≤ p) {f : X → ℝ} (hf : Measurable f) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ) ^ (1 / p) := by
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith)]
  simp only [Real.eNorm_eq_ofReal_abs]

theorem eLp_tendsto (hp : 1 ≤ p) {f : ℕ → X → ℝ} (hf : ∀ L, Measurable (f L)) :
    Tendsto (fun L => eLpNorm (f L) (ENNReal.ofReal p) μ) atTop (𝓝 0) ↔
      Tendsto (fun L => ∫⁻ x, ENNReal.ofReal |f L x| ^ p ∂μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have h1 : (fun L => eLpNorm (f L) (ENNReal.ofReal p) μ) = fun L => (∫⁻ x, ENNReal.ofReal |f L x| ^ p ∂μ) ^ (1 / p) :=
    funext fun L => eLp_eq hp (hf L)
  rw [h1]
  constructor <;> intro h
  · have h2 := h.ennrpow_const p
    rw [ENNReal.zero_rpow_of_pos hp0] at h2
    refine h2.congr fun L => ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  · have h2 := h.ennrpow_const (1 / p)
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at h2

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableAdd G]

/-- Convergence in L^p on K' implies convergence in L^p on K of the functions translated by converging elements, if the
translations map K into K'. -/
theorem trans_tendsto {μ : Measure G} [μ.IsAddLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (hp : 1 ≤ p) {f : ℕ → G → ℝ} {f₀ : G → ℝ} (hf : ∀ L, Measurable (f L)) (hf₀ : Measurable f₀) {K K' : Set G}
    (hKm : MeasurableSet K) (hK' : MeasurableSet K') (h : ∀ L, ∫⁻ x in K', ENNReal.ofReal |f L x| ^ p ∂μ ≠ ⊤)
    (h₀ : ∫⁻ x in K', ENNReal.ofReal |f₀ x| ^ p ∂μ ≠ ⊤)
    (hl : Tendsto (fun L => ∫⁻ x in K', ENNReal.ofReal |f L x - f₀ x| ^ p ∂μ) atTop (𝓝 0))
    {a : ℕ → G} {a₀ : G} (ha : Tendsto a atTop (𝓝 a₀)) (hK : ∀ L, ∀ x ∈ K, a L + x ∈ K') (hK₀ : ∀ x ∈ K, a₀ + x ∈ K') :
    Tendsto (fun L => ∫⁻ x in K, ENNReal.ofReal |f L (a L + x) - f₀ (a₀ + x)| ^ p ∂μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  -- the functions cut off outside K'
  have hi : ∀ g : G → ℝ, ∫⁻ x, ENNReal.ofReal |K'.indicator g x| ^ p ∂μ = ∫⁻ x in K', ENNReal.ofReal |g x| ^ p ∂μ := by
    intro g
    rw [← lintegral_indicator hK']
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ K'
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0]
  have hL : ∀ {g : G → ℝ}, Measurable g → ∫⁻ x in K', ENNReal.ofReal |g x| ^ p ∂μ ≠ ⊤ →
      MemLp (K'.indicator g) (ENNReal.ofReal p) μ := by
    intro g hg hg'
    rw [memLp_iff, eLp_eq hp (hg.indicator hK'), hi]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hg'
  have m := fun L => hL (hf L) (h L)
  have m₀ := hL hf₀ h₀
  have h1 : Tendsto (fun L => (m L).toLp _) atTop (𝓝 (m₀.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    refine (eLp_tendsto hp fun L => ((hf L).indicator hK').sub (hf₀.indicator hK')).2 ?_
    refine hl.congr fun L => ?_
    rw [← hi]
    refine lintegral_congr fun x => ?_
    rw [Pi.sub_apply]
    by_cases hx : x ∈ K'
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, sub_zero]
  -- the translations
  let T : G → C(G, G) := fun b => ⟨fun x => b + x, continuous_const.add continuous_id⟩
  have hT : Continuous T := by
    have h2 : Continuous fun q : G × G => q.1 + q.2 := continuous_add
    exact (ContinuousMap.curry ⟨_, h2⟩).continuous
  have hTm : ∀ b, MeasurePreserving (T b) μ μ := fun b => measurePreserving_add_left μ b
  have h2 := h1.compMeasurePreservingLp ((hT.tendsto a₀).comp ha) (fun L => hTm (a L)) (hTm a₀) ENNReal.ofReal_ne_top
  have h3 : Tendsto (fun L => ((m L).comp_measurePreserving (hTm (a L))).toLp _) atTop
      (𝓝 ((m₀.comp_measurePreserving (hTm a₀)).toLp _)) := h2
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at h3
  have mt : ∀ {g : G → ℝ} (b : G), Measurable g → Measurable (K'.indicator g ∘ T b) := fun b hg =>
    (hg.indicator hK').comp (measurable_const_add b)
  have h4 := (eLp_tendsto hp fun L => (mt (a L) (hf L)).sub (mt a₀ hf₀)).1 h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le) fun L => ?_
  refine le_trans (setLIntegral_mono' hKm fun x hx => le_of_eq ?_) (setLIntegral_le_lintegral _ _)
  change _ = ENNReal.ofReal |K'.indicator (f L) (a L + x) - K'.indicator f₀ (a₀ + x)| ^ p
  rw [indicator_of_mem (hK L x hx), indicator_of_mem (hK₀ x hx)]

end Trans

#print axioms pot_Lp
#print axioms Appr.tendsto
#print axioms trans_tendsto

end XXZ.AnnalsGibbs.TBA.Lim.Grad
