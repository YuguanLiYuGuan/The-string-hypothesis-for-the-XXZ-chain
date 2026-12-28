import XXZ.ArithmeticWeak
import XXZ.ArithmeticPairs
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace XXZ.Arithmetic

/-! Ordered pairs of roots, including the diagonal with its multiplicity. -/

private theorem rootSum_any (s : Multiset ℂ) (f : ℂ → ℝ) :
    Integrable f (rootSum s) ∧
    ∫ z, f z ∂rootSum s = (s.map (fun z => f (z / 2))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [rootSum]
  | cons z s ih =>
    have hz : Integrable f (Measure.dirac (z/2)) := integrable_dirac (by simp)
    rw [show rootSum (z ::ₘ s) = Measure.dirac (z / 2) + rootSum s by simp [rootSum]]
    exact ⟨hz.add_measure ih.1, by
      rw [integral_add_measure hz ih.1, integral_dirac, ih.2,
        Multiset.map_cons, Multiset.sum_cons]⟩

private theorem rootLaw_any (P : ℤ[X]) (h : 0 < P.natDegree) (f : ℂ → ℝ) :
    ∫ z, f z ∂(rootLaw P h : Measure ℂ) =
    ((polyC P).roots.map (fun z => f (z/2))).sum / P.natDegree := by
  change ∫ z, f z ∂((P.natDegree : ℝ≥0∞)⁻¹ • rootSum (polyC P).roots) = _
  rw [integral_smul_measure, (rootSum_any _ _).2, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

def pairMeasure (μ : ProbabilityMeasure ℂ) := (μ : Measure ℂ).prod (μ : Measure ℂ)

instance pairProbability (μ : ProbabilityMeasure ℂ) : IsProbabilityMeasure (pairMeasure μ) := by
  unfold pairMeasure
  infer_instance

theorem pair_integral_lower (P : ℤ[X]) (hd : 0 < P.natDegree)
    (f : ℂ × ℂ → ℝ) (hi : Integrable f (pairMeasure (rootLaw P hd)))
    (hb : ∀ z ∈ (polyC P).roots, ∀ w ∈ (polyC P).roots,
      Real.log ‖z-w‖ ≤ f (z/2, w/2)) :
    -2 * rate P ≤ ∫ x, f x ∂pairMeasure (rootLaw P hd) := by
  have hp : P ≠ 0 := by intro e; simp [e] at hd
  have hm : 0 < (P.natDegree : ℝ) := by exact_mod_cast hd
  have bound := log_pairs_lower P hp
  change -(2 * (P.natDegree : ℝ)) * Real.log ‖(polyC P).leadingCoeff‖ ≤
    ((polyC P).roots.map (fun z => ((polyC P).roots.map (fun w => Real.log ‖z-w‖)).sum)).sum at bound
  have h : -(2 * (P.natDegree : ℝ)) * Real.log ‖(polyC P).leadingCoeff‖ ≤
      ((polyC P).roots.map (fun z => ((polyC P).roots.map
        (fun w => f (z/2,w/2))).sum)).sum := by
    apply bound.trans
    exact Multiset.sum_map_le_sum_map _ _ (fun z hz =>
      Multiset.sum_map_le_sum_map _ _ (fun w hw => hb z hz w hw))
  unfold pairMeasure at *
  rw [integral_prod f hi, rootLaw_any]
  simp only [rootLaw_any, div_eq_mul_inv, Multiset.sum_map_mul_right]
  unfold rate
  rw [le_mul_inv_iff₀ hm, le_mul_inv_iff₀ hm]
  simp only [div_eq_mul_inv] at h
  refine le_trans (le_of_eq ?_) h
  field_simp

variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

theorem RootLimit.pair_weak (d : RootLimit P μ) :
    Tendsto (fun n => (rootLaw (P n) (d.positive n)).prod (rootLaw (P n) (d.positive n)))
      atTop (𝓝 (μ.prod μ)) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (d.weak.prodMk_nhds d.weak)

theorem RootLimit.closed_bound (d : RootLimit P μ) {S : Set (ℂ × ℂ)}
    (hS : IsClosed S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (pairMeasure (rootLaw (P n) (d.positive n))).real S ≤
      (pairMeasure μ).real S + ε := by
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto d.pair_weak hS
  let b := (pairMeasure μ).real S + ε
  have hb : 0 < b := add_pos_of_nonneg_of_pos measureReal_nonneg he
  have hlt : (μ.prod μ : Measure (ℂ × ℂ)) S < ENNReal.ofReal b :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp (by
      rw [ENNReal.toReal_ofReal hb.le]
      exact lt_add_of_pos_right _ he)
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt hlt)] with n hn
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
    hn).le.trans_eq (ENNReal.toReal_ofReal hb.le)

def diagonal : Set (ℂ × ℂ) := {v | v.1 = v.2}
theorem closed_diagonal : IsClosed diagonal := isClosed_eq continuous_fst continuous_snd

def sep (p : ℂ × ℂ) : ℝ := ‖2*p.1 - 2*p.2‖
theorem continuous_sep : Continuous sep :=
  ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).norm

theorem RootLimit.pair_trunc (d : RootLimit P μ) {T : ℝ}
    (hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (pairMeasure (rootLaw (P n) (d.positive n))).real diagonal ≤ T + ε)
    {a C : ℝ} (ha : 0 < a) (ha' : a < 1) (hC : 1 ≤ C)
    (hb : ∀ n, ∀ z ∈ (polyC (P n)).roots, ∀ w ∈ (polyC (P n)).roots, ‖z-w‖ ≤ C)
    (hu : ∀ᵐ p ∂pairMeasure μ, sep p ≤ C) :
    Real.log a * T ≤ ∫ p, Real.log (max a (sep p)) ∂pairMeasure μ := by
  let F := cutLog sep continuous_sep ha (ha'.le.trans hC)
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp d.pair_weak F
  have heq : (∫ p, F p ∂pairMeasure μ) =
      ∫ p, Real.log (max a (sep p)) ∂pairMeasure μ :=
    integral_congr_ae (hu.mono fun _ hz => cutLog_eq hz)
  rw [← heq]
  have hla := Real.log_neg ha ha'
  have h (e : ℝ) (he : 0 < e) :
      Real.log a * (T + e) ≤ ∫ p, F p ∂pairMeasure μ := by
    have hl := (d.small.const_mul (-2)).add_const (Real.log a * (T+e))
    rw [mul_zero, zero_add] at hl
    apply le_of_tendsto_of_tendsto hl hlim
    filter_upwards [hT e he] with n hn
    let ρ := pairMeasure (rootLaw (P n) (d.positive n))
    let G := diagonal.indicator (fun _ => -Real.log a)
    have hi : Integrable G ρ := (integrable_const _).indicator closed_diagonal.measurableSet
    have hf : Integrable F ρ := F.integrable _
    have b := pair_integral_lower (P n) (d.positive n) (fun p => F p + G p) (hf.add hi) (by
      intro z hz w hw
      have hu' : sep (z/2,w/2) ≤ C := by
        simpa only [sep, mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] using hb n z hz w hw
      dsimp only [F, G]
      rw [cutLog_eq hu']
      by_cases hzw : z = w
      · subst w
        rw [Set.indicator_of_mem (by exact (show z / 2 = z / 2 from rfl) :
          (z/2,z/2) ∈ diagonal)]
        simp [sep, max_eq_left ha.le]
      · rw [Set.indicator_of_notMem (show (z/2,w/2) ∉ diagonal by
          change ¬z/2 = w/2
          exact fun he' => hzw ((div_left_inj₀ (by norm_num : (2:ℂ) ≠ 0)).mp he'))]
        simp only [sep, mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0), add_zero]
        exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)) (le_max_right ..))
    rw [integral_add hf hi, integral_indicator_const _ closed_diagonal.measurableSet,
      smul_eq_mul] at b
    change _ + _ ≤ ∫ p, F p ∂ρ
    change ρ.real diagonal ≤ T + e at hn
    change _ ≤ _ + ρ.real diagonal * _ at b
    linarith [mul_le_mul_of_nonpos_left hn hla.le]
  have ht : Tendsto (fun e : ℝ => Real.log a * (T+e)) (𝓝[>] 0) (𝓝 (Real.log a * T)) :=
    by
      have hu' : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hu'.const_add T).const_mul (Real.log a)
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

end XXZ.Arithmetic

