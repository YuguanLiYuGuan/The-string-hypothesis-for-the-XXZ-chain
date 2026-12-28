import AnnalsGibbs.ClaudeTBAQuad
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
Lemma 5.3 (lem:logquad).  The measure lives on the one-point compactification of the
rapidity plane.  Its mass at infinity is kept.  The potential is the one of (5.1) for
φ(w) = w/2, with the kernel zero at infinity.
-/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology OnePoint

namespace XXZ.AnnalsGibbs.TBA.LogQuad

scoped instance : MeasurableSpace (OnePoint ℂ) := borel _
scoped instance : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

/-- The kernel log |φ(w-w')| - c(w') with φ(w) = w/2, c(w') = log ((1+|w'|)/2). -/
def ker (w w' : ℂ) : ℝ := Real.log ‖(w - w') / 2‖ - Real.log ((1 + ‖w'‖) / 2)

/-- The kernel on the compactification, zero at infinity. -/
def kerInf (w : ℂ) (p : OnePoint ℂ) : ℝ := p.elim 0 (ker w)

/-- The potential V(w) = ∫ 𝓛(w,w') dμ(w'). -/
def V (μ : Measure (OnePoint ℂ)) (w : ℂ) : ℝ := ∫ p, kerInf w p ∂μ

/-- f_x(u) = V(x + i u) - ν log u, Section 5.2 at Δ = 1. -/
def fx (μ : Measure (OnePoint ℂ)) (x u : ℝ) : ℝ := V μ (x + u * I) - μ.real univ * Real.log u

/-- b_n = n + y_n where y_{n₀} = y and y_{n+1} = 1 - y_n, extended to all n ≥ 0. -/
def samp (n₀ n : ℕ) (y : ℝ) : ℝ := n + if Even (n + n₀) then y else 1 - y

theorem samp_self (n₀ : ℕ) (y : ℝ) : samp n₀ n₀ y = n₀ + y := by simp [samp]

theorem samp_alternates (n₀ n : ℕ) (y : ℝ) :
    samp n₀ (n+1) y - ((n+1 : ℕ):ℝ) = 1 - (samp n₀ n y - n) := by
  unfold samp
  rw [show n + 1 + n₀ = n + n₀ + 1 by ring]
  by_cases h : Even (n + n₀)
  · have : ¬ Even (n + n₀ + 1) := by rw [Nat.even_add_one]; simpa using h
    simp [h, this]
  · have : Even (n + n₀ + 1) := by rw [Nat.even_add_one]; exact h
    simp [h, this]

/-- The sum in (5.10). -/
def weighted (μ : Measure (OnePoint ℂ)) (n₀ N : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (n:ℝ) * (fx μ x (samp n₀ n y) - fx μ x (samp n₀ (n-1) y))

/-! ### Reduction to the plane -/

theorem samp_even {n₀ : ℕ} (h : Even n₀) (n : ℕ) (y : ℝ) : samp n₀ n y = smp n y := by
  unfold samp smp
  have : Even (n + n₀) ↔ Even n := by rw [Nat.even_add]; tauto
  simp only [this]

theorem samp_odd {n₀ : ℕ} (h : ¬ Even n₀) (n : ℕ) (y : ℝ) : samp n₀ n y = smp n (1 - y) := by
  unfold samp smp
  have : Even (n + n₀) ↔ ¬ Even n := by rw [Nat.even_add]; tauto
  by_cases hn : Even n <;> simp [this, hn]

theorem sum_parts (a : ℕ → ℝ) (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (n:ℝ) * (a n - a (n-1)) =
    N * a N - ∑ n ∈ Finset.range N, a n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    rw [Nat.add_sub_cancel]
    push_cast
    ring

theorem coe_embedding : MeasurableEmbedding ((↑) : ℂ → OnePoint ℂ) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding

/-- The part of the measure on the plane. -/
def fin (μ : Measure (OnePoint ℂ)) : Measure ℂ := μ.comap (↑)

theorem split (μ : Measure (OnePoint ℂ)) :
    μ = (fin μ).map (↑) + μ {∞} • Measure.dirac ∞ := by
  rw [fin, coe_embedding.map_comap, ← Measure.restrict_singleton, ← OnePoint.compl_range_coe]
  exact (Measure.restrict_add_restrict_compl coe_embedding.measurableSet_range).symm

instance (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] : IsFiniteMeasure (fin μ) := by
  refine ⟨?_⟩
  rw [fin, coe_embedding.comap_apply]
  exact measure_lt_top _ _

theorem mass_split (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] :
    μ.real univ = (fin μ).real univ + μ.real {∞} := by
  have h : μ univ = fin μ univ + μ {∞} := by
    conv_lhs => rw [split μ]
    rw [add_apply, coe_embedding.map_apply]
    simp
  rw [measureReal_def, h, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

theorem integrable_split {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] {g : OnePoint ℂ → ℝ} :
    Integrable g μ ↔ Integrable (fun w : ℂ => g w) (fin μ) := by
  conv_lhs => rw [split μ]
  rw [integrable_add_measure, coe_embedding.integrable_map_iff]
  refine and_iff_left ((integrable_dirac ?_).smul_measure (measure_ne_top _ _))
  exact eNorm_lt_top

theorem integral_split {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] {g : OnePoint ℂ → ℝ}
    (hg : Integrable (fun w : ℂ => g w) (fin μ)) :
    ∫ p, g p ∂μ = ∫ w : ℂ, g w ∂(fin μ) + μ.real {∞} * g ∞ := by
  have h2 : Integrable g (μ {∞} • Measure.dirac ∞) :=
    (integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top _ _)
  conv_lhs => rw [split μ]
  rw [integral_add_measure (coe_embedding.integrable_map_iff.2 hg) h2, coe_embedding.integral_map,
    integral_smul_measure, integral_dirac]
  rfl

theorem fin_conj {μ : Measure (OnePoint ℂ)}
    (h : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) : (fin μ).map (starRingEnd ℂ) = fin μ := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hm : Measurable (OnePoint.map (starRingEnd ℂ)) :=
    (OnePoint.continuous_map Complex.continuous_conj
      Complex.conjCLE.toHomeomorph.map_coclosedCompact.le).measurable
  ext A hA
  rw [Measure.map_apply hc hA, fin, coe_embedding.comap_apply, coe_embedding.comap_apply]
  conv_rhs => rw [← h]
  rw [Measure.map_apply hm (coe_embedding.measurableSet_image.2 hA)]
  congr 1
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe w => simp

/-! ### Integrability of the kernel for almost every real part -/

theorem ker_eq {w w' : ℂ} (h : w.re ≠ w'.re) :
    ker w w' = lg (w.re - w'.re) w'.im w.im - Real.log 2 - Real.log ((1 + ‖w'‖) / 2) := by
  have h0 : w - w' ≠ 0 := fun e => h (by rw [sub_eq_zero.1 e])
  unfold ker lg
  rw [norm_div, Real.log_div (norm_ne_zero_iff.2 h0) (by simp)]
  have : (w.re - w'.re) ^ 2 + (w.im - w'.im) ^ 2 = ‖w - w'‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  rw [this, Real.log_pow]
  simp

theorem abs_ker_le {w w' : ℂ} (h : w.re ≠ w'.re) :
    |ker w w'| ≤ Real.log (2 + ‖w‖) + near 1 (w.re - w'.re) := by
  have h0 : 0 < ‖w - w'‖ := norm_pos_iff.2 fun e => h (by rw [sub_eq_zero.1 e])
  have hw := norm_nonneg w
  have hw' := norm_nonneg w'
  have e : ker w w' = Real.log ‖w - w'‖ - Real.log (1 + ‖w'‖) := by
    unfold ker
    rw [norm_div, Real.log_div h0.ne' (by simp), Real.log_div (by positivity) (by norm_num)]
    simp
  have hn := near_nonneg 1 (w.re - w'.re)
  rw [e, abs_le]
  constructor
  · rcases le_or_gt 1 ‖w - w'‖ with h1 | h1
    · have h2 : Real.log (1 + ‖w'‖) ≤ Real.log ((2 + ‖w‖) * ‖w - w'‖) := by
        refine Real.log_le_log (by positivity) ?_
        have : ‖w'‖ ≤ ‖w‖ + ‖w - w'‖ := by
          have := norm_sub_le w (w - w')
          rwa [sub_sub_cancel] at this
        nlinarith
      rw [Real.log_mul (by positivity) h0.ne'] at h2
      linarith
    · have h2 : Real.log (1 + ‖w'‖) ≤ Real.log (2 + ‖w‖) := by
        refine Real.log_le_log (by positivity) ?_
        have : ‖w'‖ ≤ ‖w‖ + ‖w - w'‖ := by
          have := norm_sub_le w (w - w')
          rwa [sub_sub_cancel] at this
        linarith
      have h3 : |w.re - w'.re| ≤ ‖w - w'‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h4 : Real.log |w.re - w'.re| ≤ Real.log ‖w - w'‖ :=
        Real.log_le_log (abs_pos.2 (sub_ne_zero.2 h)) h3
      rw [near_eq (h3.trans h1.le)]
      rw [Real.log_abs] at h4
      linarith [neg_abs_le (Real.log (w.re - w'.re))]
  · have h2 : Real.log ‖w - w'‖ ≤ Real.log ((2 + ‖w‖) * (1 + ‖w'‖)) := by
      refine Real.log_le_log h0 ((norm_sub_le _ _).trans ?_)
      nlinarith [mul_nonneg hw hw']
    rw [Real.log_mul (by positivity) (by positivity)] at h2
    linarith

theorem measurable_ker : Measurable fun p : ℂ × ℂ => ker p.1 p.2 := by
  unfold ker; fun_prop

/-- For almost every x the line of real part x is null, and the potential converges
absolutely at x + iu for every u. -/
theorem ae_good (μ : Measure ℂ) [IsFiniteMeasure μ] : ∀ᵐ x : ℝ, (∀ᵐ w ∂μ, x ≠ w.re) ∧
    ∀ u : ℝ, Integrable (ker (x + u * I)) μ := by
  have h1 : ∀ᵐ x : ℝ, ∀ᵐ w ∂μ, x ≠ w.re := by
    have hm : MeasurableSet {p : ℝ × ℂ | p.1 ≠ p.2.re} :=
      (measurableSet_eq_fun measurable_fst (Complex.measurable_re.comp measurable_snd)).compl
    exact (Measure.ae_ae_comm hm).2 (ae_of_all _ fun w => Measure.ae_ne volume w.re)
  have h2 : ∀ᵐ x : ℝ, ∫⁻ w, ENNReal.ofReal (near 1 (x - w.re)) ∂μ < ⊤ := by
    have hm : Measurable fun p : ℝ × ℂ => ENNReal.ofReal (near 1 (p.1 - p.2.re)) := by fun_prop
    refine ae_lt_top hm.lintegral_prod_right' ?_
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have : ∀ w : ℂ, ∫⁻ x : ℝ, ENNReal.ofReal (near 1 (x - w.re)) =
        ∫⁻ x, ENNReal.ofReal (near 1 x) := fun w =>
      lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (near 1 x)) w.re
    simp only [this, lintegral_const]
    exact ENNReal.mul_ne_top (integrable_near 1).lintegral_lt_top.ne (measure_ne_top _ _)
  filter_upwards [h1, h2] with x hx hx2
  refine ⟨hx, fun u => ?_⟩
  have hn : Integrable (fun w : ℂ => near 1 (x - w.re)) μ := by
    refine ⟨(by fun_prop : Measurable fun w : ℂ => near 1 (x - w.re)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => near_nonneg _ _)]
    exact hx2
  refine ((integrable_const (Real.log (2 + ‖(x + u * I : ℂ)‖))).add hn).mono'
    (measurable_ker.comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [hx] with w hw
  have := abs_ker_le (w := (x + u * I : ℂ)) (w' := w) (by simpa using hw)
  simpa using this

/-! ### The estimate in the plane -/

theorem disc_log_nonneg (N : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ disc Real.log N y := by
  unfold disc
  have h : ∀ n ∈ Finset.range N, Real.log (smp n y) ≤ Real.log (smp N y) := by
    intro n hn
    have hnN : (n:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hn
    have h1 := smp_mem n hy
    have h2 := smp_mem N hy
    have h3 : (0:ℝ) ≤ n := n.cast_nonneg
    rcases h1.1.eq_or_lt with e | e
    · rcases n.eq_zero_or_pos with h0 | h0
      · subst h0
        rw [← e]
        simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith [h2.1])
      · have : (0:ℝ) < n := by exact_mod_cast h0
        exact Real.log_le_log (by linarith [h1.1]) (by linarith [h1.2, h2.1])
    · exact Real.log_le_log (by linarith) (by linarith [h1.2, h2.1])
  have := Finset.sum_le_sum h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

theorem disc_shift (g : ℝ → ℝ) (c : ℝ) (N : ℕ) (y : ℝ) :
    disc (fun u => g u - c) N y = disc g N y := by
  unfold disc
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- For a.e. x the positive part, integrated over 0 < y < 1, is bounded uniformly in N. -/
theorem plane_bound (μ : Measure ℂ) [IsFiniteMeasure μ] (hc : μ.map (starRingEnd ℂ) = μ)
    {m : ℝ} (hm : 0 ≤ m) {x : ℝ} (hx : ∀ᵐ w ∂μ, x ≠ w.re)
    (hi : ∀ u : ℝ, Integrable (ker (x + u * I)) μ) (N : ℕ) :
    ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal
      (disc (fun u => ∫ w, ker (x + u * I) w ∂μ - (μ.real univ + m) * Real.log u) N y) ≤
      3 * errBound * μ univ := by
  -- the pair kernel as a function of the source
  set D : ℂ → ℝ → ℝ := fun w y => disc (pairF (x - w.re) w.im) N y with hD
  have hDm : Measurable fun p : ℝ × ℂ => D p.2 p.1 := by
    simp only [hD, disc, pairF, lg]
    fun_prop
  have key : ∀ y ∈ Icc (0:ℝ) 1, ENNReal.ofReal
      (disc (fun u => ∫ w, ker (x + u * I) w ∂μ - (μ.real univ + m) * Real.log u) N y) ≤
      ∫⁻ w, ENNReal.ofReal (D w y) ∂μ := by
    intro y hy
    set g : ℂ → ℝ → ℝ := fun w u => ker (x + u * I) w - Real.log u with hg
    have hgi : ∀ u, Integrable (fun w => g w u) μ := fun u => (hi u).sub (integrable_const _)
    set P : ℂ → ℝ := fun w => disc (g w) N y with hP
    have hPi : Integrable P μ := by
      simp only [hP, disc]
      exact ((hgi _).const_mul _).sub (integrable_finsetSum _ fun n _ => hgi _)
    have e1 : disc (fun u => ∫ w, ker (x + u * I) w ∂μ - (μ.real univ + m) * Real.log u) N y =
        ∫ w, P w ∂μ - m * disc Real.log N y := by
      have e : ∀ u, ∫ w, g w u ∂μ = ∫ w, ker (x + u * I) w ∂μ - μ.real univ * Real.log u := by
        intro u
        simp only [hg]
        rw [integral_sub (hi u) (integrable_const _), integral_const, smul_eq_mul]
      simp only [hP, disc]
      rw [integral_sub ((hgi _).const_mul _) (integrable_finsetSum _ fun n _ => hgi _),
        integral_const_mul, integral_finsetSum _ fun n _ => hgi _]
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have e2 : ∀ᵐ w ∂μ, P w = disc (fun u => lg (x - w.re) w.im u - lg 0 0 u) N y := by
      filter_upwards [hx] with w hw
      have : g w = fun u => (lg (x - w.re) w.im u - lg 0 0 u) -
          (Real.log 2 + Real.log ((1 + ‖w‖) / 2)) := by
        ext u
        simp only [hg]
        rw [ker_eq (by simpa using hw), lg_zero]
        simp
        ring
      simp only [hP, this]
      exact disc_shift _ _ _ _
    have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
    have hx' : ∀ᵐ w ∂μ, x ≠ (starRingEnd ℂ w).re := by simpa using hx
    have hPi' : Integrable (fun w => P (starRingEnd ℂ w)) μ := by
      have : Integrable P (μ.map (starRingEnd ℂ)) := by rwa [hc]
      exact this.comp_measurable hconj
    have e2' : ∀ᵐ w ∂μ, P (starRingEnd ℂ w) =
        disc (fun u => lg (x - w.re) (-w.im) u - lg 0 0 u) N y := by
      have h3 : ∀ᵐ w ∂(μ.map (starRingEnd ℂ)), P w =
          disc (fun u => lg (x - w.re) w.im u - lg 0 0 u) N y := by rwa [hc]
      have := ae_of_ae_map hconj.aemeasurable h3
      simpa using this
    have e3 : ∫ w, P (starRingEnd ℂ w) ∂μ = ∫ w, P w ∂μ := by
      have h3 : AEStronglyMeasurable P (μ.map (starRingEnd ℂ)) := by
        rw [hc]; exact hPi.aestronglyMeasurable
      rw [← integral_map hconj.aemeasurable h3, hc]
    have e4 : ∀ᵐ w ∂μ, (P w + P (starRingEnd ℂ w)) / 2 = D w y := by
      filter_upwards [e2, e2'] with w h3 h4
      rw [h3, h4]
      simp only [hD, disc, pairF]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      ring
    have hDi : Integrable (fun w => D w y) μ := ((hPi.add hPi').div_const 2).congr e4
    have e5 : ∫ w, P w ∂μ = ∫ w, D w y ∂μ := by
      rw [← integral_congr_ae e4, integral_div, integral_add hPi hPi', e3]
      ring
    calc _ ≤ ENNReal.ofReal (∫ w, D w y ∂μ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [e1, e5]
          linarith [mul_nonneg hm (disc_log_nonneg N hy)]
      _ ≤ ENNReal.ofReal (∫ w, max (D w y) 0 ∂μ) :=
          ENNReal.ofReal_le_ofReal (integral_mono hDi hDi.pos_part fun w => le_max_left _ _)
      _ = ∫⁻ w, ENNReal.ofReal (max (D w y) 0) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hDi.pos_part (ae_of_all _ fun w => le_max_right _ _)
      _ = _ := by
          refine lintegral_congr fun w => ?_
          rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  calc _ ≤ ∫⁻ y in Icc (0:ℝ) 1, ∫⁻ w, ENNReal.ofReal (D w y) ∂μ :=
        setLIntegral_mono' measurableSet_Icc key
    _ = ∫⁻ w, (∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (D w y)) ∂μ :=
        lintegral_lintegral_swap hDm.ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ _, 3 * errBound ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hx] with w hw
        exact pair_bound (sub_ne_zero.2 hw) w.im N
    _ = _ := by rw [lintegral_const]

/-! ### The lemma -/

theorem V_eq {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] {w : ℂ}
    (h : Integrable (ker w) (fin μ)) : V μ w = ∫ w', ker w w' ∂(fin μ) := by
  unfold V
  rw [integral_split (g := kerInf w) (by exact h)]
  simp [kerInf]

/-- The constant of Lemma 5.3. -/
def logConst : ℝ := (3 * errBound).toReal

theorem ofReal_logConst : ENNReal.ofReal logConst = 3 * errBound :=
  ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by simp) errBound_ne_top)

/-- Lemma 5.3 for almost every x, before integration over x: the potential converges
absolutely on the whole vertical line and the positive part of the weighted sum has
integral over 0 < y < 1 at most C ν, uniformly in N and in the parity of n₀. -/
theorem weighted_bound (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ]
    (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) :
    ∀ᵐ x : ℝ, (∀ u : ℝ, Integrable (kerInf (x + u * I)) μ) ∧ ∀ n₀ N : ℕ,
      ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (weighted μ n₀ N x y) ≤
        ENNReal.ofReal (logConst * μ.real univ) := by
  filter_upwards [ae_good (fin μ)] with x ⟨hx, hi⟩
  refine ⟨fun u => integrable_split.2 (hi u), fun n₀ N => ?_⟩
  have hf : ∀ u, fx μ x u = ∫ w, ker (x + u * I) w ∂(fin μ) -
      ((fin μ).real univ + μ.real {∞}) * Real.log u := fun u => by
    rw [fx, V_eq (hi u), mass_split]
  have h0 := plane_bound (fin μ) (fin_conj hμ) (measureReal_nonneg (μ := μ) (s := {∞})) hx hi N
  have hmass : 3 * errBound * fin μ univ ≤ ENNReal.ofReal (logConst * μ.real univ) := by
    rw [ENNReal.ofReal_mul (show 0 ≤ logConst from ENNReal.toReal_nonneg), ofReal_logConst, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), fin, coe_embedding.comap_apply]
    gcongr
    exact subset_univ _
  have e : ∀ y, disc (fun u => ∫ w, ker (x + u * I) w ∂(fin μ) -
      ((fin μ).real univ + μ.real {∞}) * Real.log u) N y =
      N * fx μ x (smp N y) - ∑ n ∈ Finset.range N, fx μ x (smp n y) := by
    intro y
    simp only [disc, hf]
  simp only [e] at h0
  by_cases hn : Even n₀
  · have : ∀ y, weighted μ n₀ N x y =
        N * fx μ x (smp N y) - ∑ n ∈ Finset.range N, fx μ x (smp n y) := by
      intro y
      unfold weighted
      simp only [samp_even hn]
      exact sum_parts (fun n => fx μ x (smp n y)) N
    simp only [this]
    exact h0.trans hmass
  · have : ∀ y, weighted μ n₀ N x y =
        N * fx μ x (smp N (0 + 1 - y)) - ∑ n ∈ Finset.range N, fx μ x (smp n (0 + 1 - y)) := by
      intro y
      unfold weighted
      simp only [samp_odd hn, zero_add]
      exact sum_parts (fun n => fx μ x (smp n (1 - y))) N
    simp only [this]
    rw [lint_refl 0 (fun y => ENNReal.ofReal (N * fx μ x (smp N y) -
      ∑ n ∈ Finset.range N, fx μ x (smp n y))), zero_add]
    exact h0.trans hmass

theorem measurable_weighted (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] (n₀ N : ℕ) :
    Measurable fun p : ℝ × ℝ => weighted μ n₀ N p.1 p.2 := by
  have hk : StronglyMeasurable fun p : ℂ × ℂ => ker p.1 p.2 := measurable_ker.stronglyMeasurable
  have hV : Measurable (V μ) := by
    have h1 : Measurable fun w => ∫ w', ker w w' ∂(fin μ) :=
      hk.integral_prod_right.measurable
    have hs : MeasurableSet {w : ℂ | Integrable (ker w) (fin μ)} :=
      measurableSet_integrable hk
    have h2 : V μ = {w : ℂ | Integrable (ker w) (fin μ)}.indicator
        (fun w => ∫ w', ker w w' ∂(fin μ)) := by
      ext w
      by_cases hw : Integrable (ker w) (fin μ)
      · rw [indicator_of_mem (by exact hw), V_eq hw]
      · rw [indicator_of_notMem (by exact hw), V]
        exact integral_undef fun h => hw (integrable_split.1 h)
    rw [h2]
    exact h1.indicator hs
  have hsamp : ∀ n, Measurable (samp n₀ n) := fun n => by
    unfold samp
    split_ifs <;> fun_prop
  have hfx : ∀ n, Measurable fun p : ℝ × ℝ => fx μ p.1 (samp n₀ n p.2) := by
    intro n
    unfold fx
    have h3 : Measurable fun p : ℝ × ℝ => ((p.1:ℂ) + (samp n₀ n p.2 : ℝ) * I) := by
      have := hsamp n
      fun_prop
    exact (hV.comp h3).sub (measurable_const.mul (Real.measurable_log.comp
      ((hsamp n).comp measurable_snd)))
  unfold weighted
  exact Finset.measurable_sum _ fun n _ => measurable_const.mul ((hfx n).sub (hfx (n-1)))

theorem inner_le {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (g y) ≤ ENNReal.ofReal C) :
    ∫ y in (0:ℝ)..1, max (g y) 0 ≤ C := by
  have hm : Measurable fun y => max (g y) 0 := hg.max measurable_const
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun y => max (g y) 0 :=
    ae_of_all _ fun y => le_max_right _ _
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hC (le_trans (le_of_eq (lintegral_congr fun y => ?_)) h)
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

/-- Lemma 5.3 (lem:logquad).  There is an absolute constant C such that for every
conjugation invariant positive measure μ of mass ν on ℂ ∪ {∞}, every bounded interval
K = [A,B], every N and every starting index n₀ of the alternation,
  ∫_K ∫_0^1 (Σ_{n=1}^N n [f_x(b_n) - f_x(b_{n-1})])₊ dy dx ≤ C (B-A) ν.
The potential converges absolutely at x+iu for all u and almost every x, and the
integrand is integrable. -/
theorem lemma_5_3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ],
    μ.map (OnePoint.map (starRingEnd ℂ)) = μ →
    (∀ᵐ x : ℝ, ∀ u : ℝ, Integrable (kerInf (x + u * I)) μ) ∧
    ∀ (A B : ℝ), A ≤ B → ∀ n₀ N : ℕ,
      IntegrableOn (fun p : ℝ × ℝ => max (∑ n ∈ Finset.Icc 1 N,
        (n:ℝ) * (fx μ p.1 (samp n₀ n p.2) - fx μ p.1 (samp n₀ (n-1) p.2))) 0)
        (Icc A B ×ˢ Icc 0 1) ∧
      ∫ x in A..B, ∫ y in (0:ℝ)..1, max (∑ n ∈ Finset.Icc 1 N,
        (n:ℝ) * (fx μ x (samp n₀ n y) - fx μ x (samp n₀ (n-1) y))) 0 ≤
        C * (B - A) * μ.real univ := by
  refine ⟨logConst, ENNReal.toReal_nonneg, fun μ _ hμ => ?_⟩
  have hb := weighted_bound μ hμ
  refine ⟨hb.mono fun x h => h.1, fun A B hAB n₀ N => ?_⟩
  have hC : 0 ≤ logConst * μ.real univ := mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg
  have hm := measurable_weighted μ n₀ N
  have hm' : Measurable fun p : ℝ × ℝ => max (weighted μ n₀ N p.1 p.2) 0 := hm.max measurable_const
  have hof : ∀ x y, ENNReal.ofReal (max (weighted μ n₀ N x y) 0) =
      ENNReal.ofReal (weighted μ n₀ N x y) := fun x y => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  change IntegrableOn (fun p : ℝ × ℝ => max (weighted μ n₀ N p.1 p.2) 0) (Icc A B ×ˢ Icc 0 1) ∧
    ∫ x in A..B, ∫ y in (0:ℝ)..1, max (weighted μ n₀ N x y) 0 ≤ logConst * (B - A) * μ.real univ
  constructor
  · refine ⟨hm'.aestronglyMeasurable, ?_⟩
    have hnn : 0 ≤ᵐ[volume.restrict (Icc A B ×ˢ Icc (0:ℝ) 1)]
        fun p : ℝ × ℝ => max (weighted μ n₀ N p.1 p.2) 0 := ae_of_all _ fun p => le_max_right _ _
    rw [hasFiniteIntegral_iff_ofReal hnn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hm'.ennreal_ofReal.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal
      (logConst * μ.real univ)) ?_) ?_
    · refine ae_restrict_of_ae ?_
      filter_upwards [hb] with x hx
      have := hx.2 n₀ N
      simp only [← hof] at this
      exact this
    · rw [lintegral_const]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      simp
  · have h1 : ∀ᵐ x : ℝ, ∫ y in (0:ℝ)..1, max (weighted μ n₀ N x y) 0 ≤
        logConst * μ.real univ := by
      filter_upwards [hb] with x hx
      exact inner_le (hm.comp measurable_prodMk_left) hC (hx.2 n₀ N)
    rw [intervalIntegral.integral_of_le hAB]
    calc _ ≤ ∫ _ in Ioc A B, logConst * μ.real univ := by
          have hnn : 0 ≤ᵐ[volume.restrict (Ioc A B)]
              fun x => ∫ y in (0:ℝ)..1, max (weighted μ n₀ N x y) 0 := ae_of_all _ fun x =>
            intervalIntegral.integral_nonneg zero_le_one fun y _ => le_max_right _ _
          exact integral_mono_of_nonneg hnn (integrable_const _) (ae_restrict_of_ae h1)
      _ = _ := by
          rw [integral_const]
          simp [hAB]
          ring

#print axioms lemma_5_3
#print axioms weighted_bound
end XXZ.AnnalsGibbs.TBA.LogQuad
end
