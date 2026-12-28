import ZeroEnds

/-! Splitting the path integral by the total number of events.
At a current triple s, |s.right| events are charged at this site. The bond
leaving the last site has to be empty. Tonelli is used for the weights of
balanced records, also for negative b. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original

def width (s : Triple) : ℕ := s.2.1.events.length

theorem width_measurable : Measurable width := length_measurable.comp measurable_snd.fst

theorem rate_measurable (b Δ z : ℝ) : Measurable (Function.uncurry (rate b Δ z)) := by
  change Measurable fun p : Triple × Triple => rate b Δ z p.1 p.2
  simpa only [Function.uncurry, Function.comp_def, link_rate, Complex.ofReal_re] using
    Complex.continuous_re.measurable.comp (link_measurable b Δ z)

theorem left_measurable (b z : ℝ) : Measurable (leftWeight b z) := by
  apply Measurable.ite ((measurable_fst (measurableSet_singleton empty)).inter legal_measurable)
  · exact ((measurable_of_countable fun i : ℕ => b ^ i).comp width_measurable).mul
      ((measurable_of_countable fun i : Bool => Real.exp (if i then z else 0)).comp
        measurable_snd.snd)
  · exact measurable_const

theorem right_measurable : Measurable rightWeight :=
  measurable_const.indicator
    (legal_measurable.inter (measurable_snd.fst (measurableSet_singleton empty)))

def grade (b Δ z : ℝ) : ℕ → ℕ → Triple → ℝ≥0∞
  | 0, k, s => if k = 0 then ENNReal.ofReal (rightWeight s) else 0
  | n+1, k, s =>
    if width s ≤ k then
      ∫⁻ q : Record × Bool, ENNReal.ofReal (rate b Δ z s (s.2.1,q)) *
        grade b Δ z n (k-width s) (s.2.1,q) ∂tailLaw
    else 0

theorem grade_measurable (b Δ z : ℝ) (n k : ℕ) : Measurable (grade b Δ z n k) := by
  induction n generalizing k with
  | zero =>
    change Measurable fun s => if k = 0 then ENNReal.ofReal (rightWeight s) else 0
    exact Measurable.ite (MeasurableSet.const _) right_measurable.ennreal_ofReal measurable_const
  | succ n ih =>
    have h : Measurable (fun p : Triple × ℕ => grade b Δ z n p.2 p.1) :=
      measurable_from_prod_countable_left ih
    have hx : Measurable (fun p : Triple × (Record × Bool) => (p.1.2.1,p.2)) :=
      measurable_fst.snd.fst.prodMk measurable_snd
    have hk : Measurable (fun p : Triple × (Record × Bool) => k - width p.1) := (measurable_of_countable (fun a => k - a)).comp
      (width_measurable.comp (measurable_fst (β := Record × Bool)))
    change Measurable fun s => if width s ≤ k then _ else (0 : ℝ≥0∞)
    refine Measurable.ite (measurableSet_le width_measurable measurable_const) ?_ measurable_const
    exact Measurable.lintegral_prod_right'
      (((rate_measurable b Δ z).comp (measurable_fst.prodMk hx)).ennreal_ofReal.mul
        (h.comp (hx.prodMk hk)))

private theorem shift_sum (f : ℕ → ℝ≥0∞) (a : ℕ) (hz : ∀ k, k < a → f k = 0) :
    ∑' k, f k = ∑' k, f (k+a) := by
  have hi : Function.Injective (fun k : ℕ => k + a) := fun _ _ h => Nat.add_right_cancel h
  refine (hi.tsum_eq (f := f) ?_).symm
  intro k hk
  exact ⟨k-a,Nat.sub_add_cancel (le_of_not_gt (fun h => hk (hz k h)))⟩

theorem grade_sum_succ (b Δ z : ℝ) (n : ℕ) (s : Triple) :
    ∑' k, grade b Δ z (n+1) k s =
      ∫⁻ q : Record × Bool, ENNReal.ofReal (rate b Δ z s (s.2.1,q)) *
        (∑' k, grade b Δ z n k (s.2.1,q)) ∂tailLaw := by
  rw [shift_sum _ (width s)]
  · simp only [grade, Nat.le_add_left, ite_true, Nat.add_sub_cancel, ← ENNReal.tsum_mul_left]
    symm
    apply lintegral_tsum
    intro k
    have hm : Measurable (fun q : Record × Bool => (s.2.1,q)) :=
      measurable_const.prodMk measurable_id
    exact ((((rate_measurable _ _ _).comp (measurable_const.prodMk hm)).ennreal_ofReal).mul
      ((grade_measurable _ _ _ _ k).comp hm)).aemeasurable
  · exact fun k hk => by rw [grade,ite_eq_right (Nat.not_le.mpr hk)]

theorem grade_sum (b Δ z : ℝ) (n : ℕ) :
    (fun s => ∑' k, grade b Δ z n k s) =ᵐ[siteLaw]
      fun s => ENNReal.ofReal (((realStep b Δ z ^ n) rightReal) s) := by
  induction n with
  | zero =>
    filter_upwards [rightReal_ae] with s h
    simp [grade,h]
  | succ n ih =>
    let f := (realStep b Δ z ^ n) rightReal
    have hp := (Lp.coeFn_nonneg f).mpr (realStep_pow_nonneg b Δ z n rightReal_nonneg)
    rw [pow_succ',mul_apply_eq_comp]
    filter_upwards [ae_shared (Measure.ae_ae_eq_curry_of_prod ih),
      ae_shared (Measure.ae_ae_of_ae_prod hp), realRow_integrable b Δ z f,
      realStep_ae b Δ z f (Filter.EventuallyEq.refl _ _)] with s he hn hi hs
    rw [hs, realRow, ofReal_integral_eq_lintegral_ofReal hi, grade_sum_succ]
    · apply lintegral_congr_ae
      filter_upwards [he] with q hq
      change (∑' k, grade b Δ z n k (s.2.1,q)) = ENNReal.ofReal (f (s.2.1,q)) at hq
      rw [hq, ENNReal.ofReal_mul (rate_nonneg _ _ _ _ _)]
    · filter_upwards [hn] with q hq
      exact mul_nonneg (rate_nonneg _ _ _ _ _) hq

def pathGrade (b Δ z : ℝ) (n k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-z * ((n+1 : ℕ) : ℝ) / 2)) *
    ∫⁻ s : Triple, ENNReal.ofReal (leftWeight b z s) * grade b Δ z n k s ∂siteLaw

theorem pathGrade_sum (b Δ z : ℝ) (n : ℕ) :
    ∑' k, pathGrade b Δ z n k = ENNReal.ofReal (pathPartition b Δ z (n+1)).re := by
  let f : RSpace := (realStep b Δ z ^ n) rightReal
  have hp := (Lp.coeFn_nonneg f).mpr (realStep_pow_nonneg b Δ z n rightReal_nonneg)
  have hi : Integrable (fun s => leftWeight b z s * f s) siteLaw := (leftWeight_memLp b z).integrable_mul (Lp.memLp f)
  have hn : 0 ≤ᵐ[siteLaw] (fun s => leftWeight b z s * f s) := by
    filter_upwards [hp] with s hs
    exact mul_nonneg (leftWeight_nonneg b z s) hs
  have hm (k : ℕ) : AEMeasurable (fun s =>
      ENNReal.ofReal (leftWeight b z s) * grade b Δ z n k s) siteLaw :=
    ((left_measurable b z).ennreal_ofReal.mul (grade_measurable b Δ z n k)).aemeasurable
  unfold pathGrade
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum hm, pathPartition, Nat.add_sub_cancel,
    rightEnd, ← RealPart.I_S_pow (step_real b Δ z), leftEnd_real, ← Complex.ofReal_mul,
    Complex.ofReal_re, ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  change _ = ENNReal.ofReal (∫ s, leftWeight b z s * f s ∂siteLaw)
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [grade_sum b Δ z n] with s hs
  rw [ENNReal.tsum_mul_left, hs, ENNReal.ofReal_mul (leftWeight_nonneg _ _ _)]

theorem pathGrade_hasSum (b Δ z : ℝ) (n : ℕ) :
    HasSum (fun k => (pathGrade b Δ z n k).toReal) (pathPartition b Δ z (n+1)).re := by
  have hf : ∑' k, pathGrade b Δ z n k ≠ ⊤ := by rw [pathGrade_sum]; exact ENNReal.ofReal_ne_top
  have h := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hf), pathGrade_sum,
    ENNReal.toReal_ofReal (path_positive _ _ _ _).1.le] at h
  exact h

theorem grade_even (b Δ z : ℝ) (n k : ℕ) (s : Triple) (ho : ¬ Even k) :
    grade b Δ z n k s = 0 := by
  induction n generalizing s k with
  | zero => rw [grade,ite_eq_right (fun h : k = 0 => ho (by rw [h]; exact ⟨0, rfl⟩))]
  | succ n ih =>
    rw [grade]
    split
    · rename_i hk
      have hc : ¬ Even (k - width s) := by
        intro h
        apply ho
        simpa only [Nat.sub_add_cancel hk] using h.add
          (show Even (width s) from even_events s.2.1.balanced)
      simp [ih _ _ hc]
    · rfl

theorem pathGrade_even (b Δ z : ℝ) (n k : ℕ) (ho : ¬ Even k) :
    pathGrade b Δ z n k = 0 := by
  simp [pathGrade, fun s => grade_even b Δ z n k s ho]

end XXZ.AnnalsGibbs.Original
