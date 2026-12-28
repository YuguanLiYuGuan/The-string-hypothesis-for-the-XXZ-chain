import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Truncated logarithms of finitely many points (13b_precision.tex:205-250, "Common contours").  For points p_1,...,p_N with
multiplicity let n(z,r) be their number in the closed disc of radius r about z.  The cost of replacing log|z-p_i| by
log max(|z-p_i|, r₀) is the integral of n(z,r)/r.  Discs with more than L/log²(1/r) + m points are selected by the Vitali
covering lemma, and the cost is estimated at every point that is not the centre of such a disc.  The points are a finite
family in a metric space, in the applications the plane of the rapidity.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc

/-! ### The cost of the truncation -/

section Count
variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {p : ι → X} {z : X} {ε δ r₀ L m : ℝ}

open Classical in
/-- n(z,r), the number of the points p_i in the closed disc of radius r about z, with multiplicity. -/
def cnt (p : ι → X) (z : X) (r : ℝ) : ℕ := (Finset.univ.filter fun i => dist z (p i) ≤ r).card

/-- The cost Σ_i [log max(|z-p_i|, r₀) - log|z-p_i|] of the truncation at the radius r₀. -/
def cost (p : ι → X) (r₀ : ℝ) (z : X) : ℝ := ∑ i, (Real.log (max (dist z (p i)) r₀) - Real.log (dist z (p i)))

/-- 1_{d ≤ r}/r, the contribution of a point at the distance d. -/
def one (d r : ℝ) : ℝ := (if d ≤ r then 1 else 0) / r

theorem one_integrable {d : ℝ} (hd : 0 < d) (a b : ℝ) : IntervalIntegrable (one d) volume a b := by
  refine (intervalIntegrable_const (c := d⁻¹)).mono_fun' ?_ (Eventually.of_forall fun r => ?_)
  · have : Measurable (one d) := by
      unfold one
      exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).div measurable_id
    exact this.aestronglyMeasurable
  · change ‖one d r‖ ≤ d⁻¹
    unfold one
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (hd.le.trans h)), one_div]
      exact inv_anti₀ hd h
    · rw [zero_div, norm_zero]
      exact (inv_pos.2 hd).le

/-- log max(d, r₀) - log d = ∫_δ^{r₀} 1_{d ≤ r} dr/r for 0 ≤ δ ≤ d. -/
theorem one_integral {d : ℝ} (hd : 0 < d) (h0 : δ ≤ r₀) (h1 : δ ≤ d) :
    ∫ r in δ..r₀, one d r = Real.log (max d r₀) - Real.log d := by
  have hz : ∀ a b : ℝ, a ≤ b → b ≤ d → ∫ r in a..b, one d r = 0 := fun a b hab hb => by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [Measure.ae_ne volume d] with r hr hm
    rw [uIoc_of_le hab] at hm
    unfold one
    rw [ite_eq_right (not_le.2 (lt_of_le_of_ne (hm.2.trans hb) hr)), zero_div]
  rcases le_total r₀ d with h | h
  · rw [hz _ _ h0 h, max_eq_left h, sub_self]
  · have h2 : ∫ r in d..r₀, one d r = ∫ r in d..r₀, 1 / r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le h] at hr
      unfold one; rw [ite_eq_left hr.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (one_integrable hd δ d) (one_integrable hd d r₀),
      hz _ _ h1 le_rfl, zero_add, max_eq_right h, h2, integral_one_div_of_pos hd (hd.trans_le h),
      Real.log_div (hd.trans_le h).ne' hd.ne']

theorem cnt_div (p : ι → X) (z : X) (r : ℝ) : (cnt p z r : ℝ) / r = ∑ i, one (dist z (p i)) r := by
  classical
  unfold cnt one
  rw [Finset.card_filter, ← Finset.sum_div]
  push_cast
  rfl

theorem cnt_integrable (hp : ∀ i, 0 < dist z (p i)) (a b : ℝ) :
    IntervalIntegrable (fun r => (cnt p z r : ℝ) / r) volume a b := by
  have h := IntervalIntegrable.sum Finset.univ fun i _ => one_integrable (hp i) a b
  refine h.congr fun r _ => ?_
  rw [Finset.sum_apply, cnt_div]

/-- **The cost of the truncation** is ∫_δ^{r₀} n(z,r) dr/r if z is none of the points and no point is closer to z than δ ≥ 0. -/
theorem cost_eq_integral (h0 : δ ≤ r₀) (hp : ∀ i, 0 < dist z (p i)) (hd : ∀ i, δ ≤ dist z (p i)) :
    cost p r₀ z = ∫ r in δ..r₀, (cnt p z r : ℝ) / r := by
  simp_rw [cnt_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => one_integrable (hp i) δ r₀]
  exact Finset.sum_congr rfl fun i _ => (one_integral (hp i) h0 (hd i)).symm

/-- The form with the integral from 0, for a point z that is none of the points p_i. -/
theorem cost_eq_integral_zero (h0 : 0 ≤ r₀) (hp : ∀ i, 0 < dist z (p i)) :
    cost p r₀ z = ∫ r in (0:ℝ)..r₀, (cnt p z r : ℝ) / r := cost_eq_integral h0 hp fun i => (hp i).le

/-- No term of the cost is negative if z is none of the points. -/
theorem cost_term_nonneg {d : ℝ} (hd : 0 < d) (r₀ : ℝ) : 0 ≤ Real.log (max d r₀) - Real.log d :=
  sub_nonneg.2 (Real.log_le_log hd (le_max_left _ _))

theorem cost_nonneg (hp : ∀ i, 0 < dist z (p i)) (r₀ : ℝ) : 0 ≤ cost p r₀ z :=
  Finset.sum_nonneg fun i _ => cost_term_nonneg (hp i) r₀

/-! ### Discs with many points -/

/-- The pairs of a centre and a radius δ ≤ r ≤ r₀ for which the closed disc contains more than L/log²(1/r) + m of the points. -/
def heavy (p : ι → X) (L m δ r₀ : ℝ) : Set (X × ℝ) :=
  {a | δ ≤ a.2 ∧ a.2 ≤ r₀ ∧ L / Real.log (1 / a.2) ^ 2 + m < cnt p a.1 a.2}

theorem exp_sq_mono {a b : ℝ} (hb : 2 ≤ b) (hab : b ≤ a) : Real.exp (-a) * a ^ 2 ≤ Real.exp (-b) * b ^ 2 := by
  have h3 : a ≤ b * Real.exp ((a-b)/2) := by
    have := Real.add_one_le_exp ((a-b)/2)
    nlinarith
  have h4 : a^2 ≤ b^2 * Real.exp (a-b) := by
    have e : Real.exp (a-b) = Real.exp ((a-b)/2)^2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h3 2
  calc Real.exp (-a) * a^2 ≤ Real.exp (-a) * (b^2 * Real.exp (a-b)) := by gcongr
    _ = (Real.exp (-a) * Real.exp (a-b)) * b^2 := by ring
    _ = Real.exp (-b) * b^2 := by rw [← Real.exp_add]; congr 2; ring

/-- r log²(1/r) is increasing for 0 < r ≤ e^{-2}. -/
theorem rlog_mono {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ Real.exp (-2)) :
    r * Real.log (1 / r) ^ 2 ≤ s * Real.log (1 / s) ^ 2 := by
  have hs0 := hr.trans_le hrs
  have e : ∀ t : ℝ, 0 < t → t * Real.log (1 / t) ^ 2 = Real.exp (-(-Real.log t)) * (-Real.log t) ^ 2 := fun t ht => by
    rw [neg_neg, Real.exp_log ht, one_div, Real.log_inv]
  rw [e r hr, e s hs0]
  refine exp_sq_mono ?_ (neg_le_neg (Real.log_le_log hr hrs))
  have := Real.log_le_log hs0 hs
  rw [Real.log_exp] at this
  linarith

/-- **The selection of discs.**  The fivefold dilations of finitely many pairwise disjoint heavy discs cover all heavy discs. -/
theorem exists_sel (hL : 0 < L) (hm : 0 ≤ m) (p : ι → X) (δ r₀ : ℝ) :
    ∃ D : Finset (X × ℝ), (∀ b ∈ D, b ∈ heavy p L m δ r₀) ∧
      ((D : Set (X × ℝ)).PairwiseDisjoint fun b => closedBall b.1 b.2) ∧
      ∀ a ∈ heavy p L m δ r₀, ∃ b ∈ D, closedBall a.1 a.2 ⊆ closedBall b.1 (5 * b.2) := by
  classical
  obtain ⟨u, hu, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (heavy p L m δ r₀) Prod.fst Prod.snd r₀ (fun a ha => ha.2.1) 5 (by norm_num)
  have hf : u.Finite := by
    refine Set.Finite.of_injOn (f := fun b : X × ℝ => Finset.univ.filter fun i => dist b.1 (p i) ≤ b.2) (t := univ)
      (fun _ _ => mem_univ _) (fun a ha b hb hab => ?_) finite_univ
    by_contra hne
    have h3 : 0 < cnt p a.1 a.2 := by
      have : (0:ℝ) < cnt p a.1 a.2 := lt_of_le_of_lt (by positivity) (hu ha).2.2
      exact_mod_cast this
    obtain ⟨i, hi⟩ := Finset.card_pos.1 h3
    have hi' : i ∈ Finset.univ.filter fun i => dist b.1 (p i) ≤ b.2 := by
      have : (Finset.univ.filter fun i => dist a.1 (p i) ≤ a.2) = Finset.univ.filter fun i => dist b.1 (p i) ≤ b.2 := hab
      rw [← this]; simpa using hi
    exact disjoint_left.1 (hd ha hb hne) (mem_closedBall'.2 (by simpa using hi)) (mem_closedBall'.2 (Finset.mem_filter.1 hi').2)
  refine ⟨hf.toFinset, fun b hb => hu (hf.mem_toFinset.1 hb), by simpa using hd, fun a ha => ?_⟩
  obtain ⟨b, hb, h⟩ := hc a ha
  exact ⟨b, hf.mem_toFinset.2 hb, h⟩

variable {D : Finset (X × ℝ)}

/-- Disjoint discs contain together at most all N points. -/
theorem sum_cnt_le (p : ι → X) (hd : (D : Set (X × ℝ)).PairwiseDisjoint fun b => closedBall b.1 b.2) :
    ∑ b ∈ D, cnt p b.1 b.2 ≤ Fintype.card ι := by
  classical
  unfold cnt
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro a ha b hb hab
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    exact disjoint_left.1 (hd ha hb hab) (mem_closedBall'.2 (Finset.mem_filter.1 hi).2)
      (mem_closedBall'.2 (Finset.mem_filter.1 hi').2)

/-- The number of the selected discs is at most N/m. -/
theorem card_sel_le (hL : 0 ≤ L) (hD : ∀ b ∈ D, b ∈ heavy p L m δ r₀)
    (hd : (D : Set (X × ℝ)).PairwiseDisjoint fun b => closedBall b.1 b.2) : (D.card : ℝ) * m ≤ Fintype.card ι := by
  calc (D.card : ℝ) * m = ∑ _b ∈ D, m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ D, (cnt p b.1 b.2 : ℝ) := Finset.sum_le_sum fun b hb => by
        have h1 := (hD b hb).2.2
        have h2 : 0 ≤ L / Real.log (1 / b.2) ^ 2 := by positivity
        linarith
    _ ≤ Fintype.card ι := by exact_mod_cast sum_cnt_le p hd

/-- log(1/r) > 2 for r < e^{-2}. -/
theorem two_lt_log {r : ℝ} (hr : 0 < r) (h : r < Real.exp (-2)) : 2 < Real.log (1 / r) := by
  have := Real.log_lt_log hr h
  rw [Real.log_exp] at this
  rw [one_div, Real.log_inv]
  linarith

/-- The sum of the radii of the selected discs is at most (N/L) r₀ log²(1/r₀). -/
theorem sum_radii_le (hL : 0 < L) (hm : 0 ≤ m) (hδ : 0 < δ) (h0 : δ ≤ r₀) (hr : r₀ < Real.exp (-2))
    (hD : ∀ b ∈ D, b ∈ heavy p L m δ r₀) (hd : (D : Set (X × ℝ)).PairwiseDisjoint fun b => closedBall b.1 b.2) :
    ∑ b ∈ D, b.2 ≤ Fintype.card ι / L * (r₀ * Real.log (1 / r₀) ^ 2) := by
  have h1 : ∀ b ∈ D, b.2 ≤ cnt p b.1 b.2 / L * (r₀ * Real.log (1 / r₀) ^ 2) := fun b hb => by
    obtain ⟨h2, h3, h4⟩ := hD b hb
    have hb0 := hδ.trans_le h2
    have h5 := two_lt_log hb0 (h3.trans_lt hr)
    have h6 : 0 < Real.log (1 / b.2) ^ 2 := by positivity
    have h7 : L < cnt p b.1 b.2 * Real.log (1 / b.2) ^ 2 := by
      rw [← div_lt_iff₀ h6]; linarith
    have h8 := rlog_mono hb0 h3 hr.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    calc b.2 * L ≤ b.2 * (cnt p b.1 b.2 * Real.log (1 / b.2) ^ 2) := by gcongr
      _ = cnt p b.1 b.2 * (b.2 * Real.log (1 / b.2) ^ 2) := by ring
      _ ≤ cnt p b.1 b.2 * (r₀ * Real.log (1 / r₀) ^ 2) := by gcongr
  have h2 : 0 < r₀ := hδ.trans_le h0
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_div]
  gcongr
  exact_mod_cast sum_cnt_le p hd

/-! ### The cost at the points that are not centres of heavy discs -/

/-- ∫_δ^{r₀} (L/log²(1/r) + m) dr/r = L/log(1/r₀) - L/log(1/δ) + m log(r₀/δ). -/
theorem weight_integral (hδ : 0 < δ) (h1 : δ ≤ r₀) (hr : r₀ < 1) (L m : ℝ) :
    IntervalIntegrable (fun r => (L / Real.log (1 / r) ^ 2 + m) / r) volume δ r₀ ∧
    ∫ r in δ..r₀, (L / Real.log (1 / r) ^ 2 + m) / r =
      (L / Real.log (1 / r₀) + m * Real.log r₀) - (L / Real.log (1 / δ) + m * Real.log δ) := by
  have h0 : ∀ r ∈ uIcc δ r₀, 0 < r ∧ Real.log (1 / r) ≠ 0 := fun r hr' => by
    rw [uIcc_of_le h1] at hr'
    have h2 := hδ.trans_le hr'.1
    refine ⟨h2, ?_⟩
    rw [one_div, Real.log_inv]
    exact neg_ne_zero.2 (Real.log_neg h2 (hr'.2.trans_lt hr)).ne
  have hi : IntervalIntegrable (fun r => (L / Real.log (1 / r) ^ 2 + m) / r) volume δ r₀ := by
    refine ContinuousOn.intervalIntegrable fun r hr' => ContinuousAt.continuousWithinAt ?_
    obtain ⟨a, b⟩ := h0 r hr'
    have c1 : ContinuousAt (fun r : ℝ => Real.log (1 / r)) r :=
      (Real.continuousAt_log (one_div_pos.2 a).ne').comp (continuousAt_const.div continuousAt_id a.ne')
    exact ((continuousAt_const.div (c1.pow 2) (pow_ne_zero 2 b)).add continuousAt_const).div continuousAt_id a.ne'
  refine ⟨hi, ?_⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => L / Real.log (1 / r) + m * Real.log r) (fun r hr' => ?_) hi
  obtain ⟨a, b⟩ := h0 r hr'
  have e : (fun r => L / Real.log (1 / r) + m * Real.log r) = fun r => L * (-Real.log r)⁻¹ + m * Real.log r := by
    funext r; rw [one_div, Real.log_inv, div_eq_mul_inv]
  have b' : -Real.log r ≠ 0 := by rwa [one_div, Real.log_inv] at b
  have d1 := (((Real.hasDerivAt_log a.ne').neg.inv b').const_mul L).add ((Real.hasDerivAt_log a.ne').const_mul m)
  rw [e]
  refine d1.congr_deriv ?_
  rw [one_div, Real.log_inv]
  have a' := a.ne'
  change L * (- -r⁻¹ / (-Real.log r) ^ 2) + m * r⁻¹ = (L / (-Real.log r) ^ 2 + m) / r
  field_simp

/-- **The cost at a point z that is the centre of no heavy disc**, if no point is closer than ε ≤ δ and at most s points are
closer than δ: cost/L ≤ 1/log(1/r₀) + (m/L) log(1/δ) + (s/L) log(δ/ε). -/
theorem cost_le₂ (hε : 0 < ε) (hεδ : ε ≤ δ) (h1 : δ ≤ r₀) (hr : r₀ < 1) (hL : 0 < L) (hm : 0 ≤ m)
    (hz : ∀ r, (z, r) ∉ heavy p L m δ r₀) (hd : ∀ i, ε ≤ dist z (p i)) {s : ℕ}
    (hs : ∀ r < δ, cnt p z r ≤ s) :
    cost p r₀ z / L ≤ 1 / Real.log (1 / r₀) + m / L * Real.log (1 / δ) + s / L * Real.log (δ / ε) := by
  have hδ := hε.trans_le hεδ
  have hr0 := hδ.trans_le h1
  have hp : ∀ i, 0 < dist z (p i) := fun i => hε.trans_le (hd i)
  have i1 := cnt_integrable hp
  rw [cost_eq_integral (hεδ.trans h1) hp hd, ← intervalIntegral.integral_add_adjacent_intervals (i1 ε δ) (i1 δ r₀)]
  -- radii below δ
  have a1 : ∫ r in ε..δ, (cnt p z r : ℝ) / r ≤ s * Real.log (δ / ε) := by
    have i2 : IntervalIntegrable (fun r : ℝ => (s:ℝ) * (1 / r)) volume ε δ := by
      refine ContinuousOn.intervalIntegrable fun r hr' => ContinuousAt.continuousWithinAt ?_
      rw [uIcc_of_le hεδ] at hr'
      exact continuousAt_const.mul (continuousAt_const.div continuousAt_id (hε.trans_le hr'.1).ne')
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hεδ (i1 ε δ) i2 fun r hr' => ?_).trans_eq ?_
    · rw [mul_one_div]
      have h3 : (cnt p z r : ℝ) ≤ s := by exact_mod_cast hs r hr'.2
      have h4 := hε.trans hr'.1
      gcongr
    · rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hε hδ]
  -- radii between δ and r₀
  have a2 : ∫ r in δ..r₀, (cnt p z r : ℝ) / r ≤ L / Real.log (1 / r₀) + m * Real.log (1 / δ) := by
    obtain ⟨i2, e2⟩ := weight_integral hδ h1 hr L m
    refine (intervalIntegral.integral_mono_on h1 (i1 δ r₀) i2 fun r hr' => ?_).trans ?_
    · have h3 : (cnt p z r : ℝ) ≤ L / Real.log (1 / r) ^ 2 + m := by
        by_contra h
        exact hz r ⟨hr'.1, hr'.2, not_le.1 h⟩
      have h4 := hδ.trans_le hr'.1
      gcongr
    · rw [e2]
      have h3 : 0 ≤ Real.log (1 / δ) := by
        rw [one_div, Real.log_inv]; exact neg_nonneg.2 (Real.log_nonpos hδ.le (h1.trans hr.le))
      have h4 : 0 ≤ L / Real.log (1 / δ) := by positivity
      have h5 : m * Real.log r₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm (Real.log_nonpos hr0.le hr.le)
      have h6 : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      rw [h6]
      rw [h6] at h4
      linarith
  rw [div_le_iff₀ hL]
  have e : (1 / Real.log (1 / r₀) + m / L * Real.log (1 / δ) + s / L * Real.log (δ / ε)) * L =
      L / Real.log (1 / r₀) + m * Real.log (1 / δ) + s * Real.log (δ / ε) := by field_simp
  rw [e]
  linarith

/-- **The normalized cost** is at most 1/log(1/r₀) + (m/L) log(1/δ) at every point z that is the centre of no heavy disc and has
no point p_i closer than δ. -/
theorem cost_le (hδ : 0 < δ) (h1 : δ ≤ r₀) (hr : r₀ < 1) (hL : 0 < L) (hm : 0 ≤ m)
    (hz : ∀ r, (z, r) ∉ heavy p L m δ r₀) (hd : ∀ i, δ ≤ dist z (p i)) :
    cost p r₀ z / L ≤ 1 / Real.log (1 / r₀) + m / L * Real.log (1 / δ) := by
  have h := cost_le₂ (s := 0) hδ le_rfl h1 hr hL hm hz hd fun r hr' => by
    unfold cnt
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    exact not_le.2 (hr'.trans_le (hd i))
  simpa using h

/-- (m/L) log(1/δ) = 2√(b/L) for δ = e^{-2b} and m = √(L/b). -/
theorem scale_eq {b : ℝ} (hL : 0 < L) (hb : 0 < b) :
    √(L / b) / L * Real.log (1 / Real.exp (-2 * b)) = 2 * √(b / L) := by
  rw [one_div, Real.log_inv, Real.log_exp]
  have h1 : √(L / b) * √(b / L) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : L / b * (b / L) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  have h2 : √(b / L) * √(b / L) = b / L := Real.mul_self_sqrt (by positivity)
  have h3 : √(b / L) ≠ 0 := by positivity
  have h4 : √(L / b) = 1 / √(b / L) := by rw [eq_div_iff h3, h1]
  rw [h4]
  have h5 : b = √(b / L) * √(b / L) * L := by rw [h2]; field_simp
  field_simp
  nlinarith

/-- **The cost with the parameters of the paper**, δ = e^{-2b} and m = √(L/b): at most 1/log(1/r₀) + 2√(b/L). -/
theorem cost_le_scale {b : ℝ} (hL : 0 < L) (hb : 0 < b) (h1 : Real.exp (-2 * b) ≤ r₀) (hr : r₀ < 1)
    (hz : ∀ r, (z, r) ∉ heavy p L (√(L / b)) (Real.exp (-2 * b)) r₀) (hd : ∀ i, Real.exp (-2 * b) ≤ dist z (p i)) :
    cost p r₀ z / L ≤ 1 / Real.log (1 / r₀) + 2 * √(b / L) := by
  have h := cost_le (Real.exp_pos _) h1 hr hL (Real.sqrt_nonneg _) hz hd
  rwa [scale_eq hL hb] at h

/-- **The second scale** (13b_precision.tex:335-347).  Let δ = e^{-2b}, m = √(L/b), let no point be closer to z than e^{-cL} ≤ δ
and let at most s points be closer than δ.  The additional cost is at most (s/L) log(δ e^{cL}) ≤ s c. -/
theorem cost_le_scale₂ {b c : ℝ} (hL : 0 < L) (hb : 0 < b) (h1 : Real.exp (-2 * b) ≤ r₀) (hr : r₀ < 1)
    (hc : 2 * b ≤ c * L)
    (hz : ∀ r, (z, r) ∉ heavy p L (√(L / b)) (Real.exp (-2 * b)) r₀) (hd : ∀ i, Real.exp (-(c * L)) ≤ dist z (p i)) {s : ℕ}
    (hs : ∀ r < Real.exp (-2 * b), cnt p z r ≤ s) :
    cost p r₀ z / L ≤ 1 / Real.log (1 / r₀) + 2 * √(b / L) + s / L * Real.log (Real.exp (-2 * b) * Real.exp (c * L)) ∧
      s / L * Real.log (Real.exp (-2 * b) * Real.exp (c * L)) ≤ s * c := by
  have h := cost_le₂ (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith)) h1 hr hL (Real.sqrt_nonneg _) hz hd hs
  rw [scale_eq hL hb, Real.exp_neg, div_inv_eq_mul] at h
  refine ⟨h, ?_⟩
  rw [← Real.exp_add, Real.log_exp]
  calc (s:ℝ) / L * (-2 * b + c * L) ≤ s / L * (c * L) := by gcongr; linarith
    _ = s * c := by field_simp

end Count

#print axioms cost_eq_integral
#print axioms exists_sel
#print axioms card_sel_le
#print axioms sum_radii_le
#print axioms cost_le_scale
#print axioms cost_le_scale₂

end XXZ.AnnalsGibbs.TBA.Trunc
end
