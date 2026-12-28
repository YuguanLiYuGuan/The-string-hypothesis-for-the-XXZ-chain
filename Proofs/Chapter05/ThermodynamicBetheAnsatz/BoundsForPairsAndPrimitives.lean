import AnnalsGibbs.ClaudeTBALog

/-!
Lemma 5.3 (lem:logquad), one conjugate pair: the sampled sum
N F(b_N) - Σ_{n<N} F(b_n) with F(u) = (log|u-ζ| + log|u+ζ̄|)/2 - log u has positive part
with bounded integral over 0 < y < 1, uniformly in N and in the pair.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace XXZ.AnnalsGibbs.TBA.LogQuad

/-- The sample b_n = n + y_n with y_0 = y and y_{n+1} = 1 - y_n. -/
def smp (n : ℕ) (y : ℝ) : ℝ := n + if Even n then y else 1 - y

@[fun_prop] theorem measurable_smp (n : ℕ) : Measurable (smp n) := by
  unfold smp
  split_ifs <;> fun_prop

theorem smp_two (m : ℕ) (y : ℝ) : smp (2*m) y = 2*m + y := by
  unfold smp
  rw [ite_eq_left (even_two_mul m)]
  push_cast; ring

theorem smp_two_add (m : ℕ) (y : ℝ) : smp (2*m+1) y = 2*m + 1 + 1 - y := by
  unfold smp
  rw [ite_eq_right (by simp)]
  push_cast; ring

theorem smp_mem (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : smp n y ∈ Icc (n:ℝ) (n+1) := by
  unfold smp
  split_ifs
  · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

theorem lint_smp (n : ℕ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ y in Icc (0:ℝ) 1, h (smp n y) = ∫⁻ u in Icc (n:ℝ) (n+1), h u := by
  by_cases hn : Even n
  · rw [← lint_shift]
    simp [smp, hn]
  · rw [← lint_refl]
    simp only [smp, hn, ite_false, add_sub_assoc]

/-- The bound for one interval. -/
def osc : ℝ≥0∞ := 2 * (1 + ∫⁻ s, ENNReal.ofReal (near 1 s))

theorem osc_ne_top : osc ≠ ∞ :=
  ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
    ⟨by simp, (integrable_near 1).lintegral_lt_top.ne⟩)

theorem osc_le (r c a : ℝ) :
    ∫⁻ v in Icc a (a+1), ∫⁻ u in Icc a (a+1), ‖lg r c u - lg r c v‖ₑ ≤ osc := by
  set A : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (1 + near 1 (s - c)) with hA
  have hAm : Measurable A := by fun_prop
  have h1 : ∀ᵐ v, v ∈ Icc a (a+1) → ∫⁻ u in Icc a (a+1), ‖lg r c u - lg r c v‖ₑ ≤
      (∫⁻ u in Icc a (a+1), A u) + A v := by
    filter_upwards [Measure.ae_ne volume c] with v hv hva
    calc _ ≤ ∫⁻ u in Icc a (a+1), (A u + A v) := by
          refine setLIntegral_mono_ae' measurableSet_Icc ?_
          filter_upwards [Measure.ae_ne volume c] with u hu hua
          rw [Real.eNorm_eq_ofReal_abs, hA, ← ENNReal.ofReal_add
            (by linarith [near_nonneg 1 (u-c)]) (by linarith [near_nonneg 1 (v-c)])]
          exact ENNReal.ofReal_le_ofReal (abs_lg_sub_lg_le r c hu hv
            (abs_le.2 ⟨by linarith [hua.1, hva.2], by linarith [hua.2, hva.1]⟩))
      _ = _ := by
          rw [lintegral_add_right _ measurable_const]
          simp
  have h2 : ∫⁻ u in Icc a (a+1), A u ≤ 1 + ∫⁻ s, ENNReal.ofReal (near 1 s) := by
    have e : ∀ u, A u = 1 + ENNReal.ofReal (near 1 (u - c)) := fun u => by
      rw [hA]
      simp only
      rw [ENNReal.ofReal_add zero_le_one (near_nonneg _ _), ENNReal.ofReal_one]
    simp only [e]
    rw [lintegral_add_left measurable_const]
    refine add_le_add (by simp) ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_))
    exact lintegral_sub_right_eq_self (fun s => ENNReal.ofReal (near 1 s)) c
  calc _ ≤ ∫⁻ v in Icc a (a+1), ((∫⁻ u in Icc a (a+1), A u) + A v) :=
        setLIntegral_mono_ae' measurableSet_Icc h1
    _ = (∫⁻ u in Icc a (a+1), A u) + ∫⁻ u in Icc a (a+1), A u := by
        rw [lintegral_add_left measurable_const]
        simp
    _ ≤ osc := by
        rw [osc, two_mul]
        exact add_le_add h2 h2

theorem single_le (r c : ℝ) (n : ℕ) : ∫⁻ y in Icc (0:ℝ) 1, ∫⁻ u in Icc (n:ℝ) (n+1),
    ‖lg r c u - lg r c (smp n y)‖ₑ ≤ osc := by
  rw [lint_smp n (fun v => ∫⁻ u in Icc (n:ℝ) (n+1), ‖lg r c u - lg r c v‖ₑ)]
  exact osc_le r c n

/-- The quadrature error, with the last partial interval. -/
def err (g : ℝ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, ((∫ u in (n:ℝ)..(n+1), g u) - g (smp n y)) +
    ∫ u in (N:ℝ)..(smp N y), (g u - g (smp N y))

/-- The error over the first M pairs of intervals. -/
def pairs (g : ℝ → ℝ) (M : ℕ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, ((∫ u in (2*m:ℝ)..(2*m+2), g u) - g (2*m + y) - g (2*m + 1 + 1 - y))

theorem sum_eq_pairs {g : ℝ → ℝ} (hi : ∀ p q, IntervalIntegrable g volume p q) (M : ℕ) (y : ℝ) :
    ∑ n ∈ Finset.range (2*M), ((∫ u in (n:ℝ)..(n+1), g u) - g (smp n y)) = pairs g M y := by
  induction M with
  | zero => simp [pairs]
  | succ M ih =>
    rw [show 2 * (M+1) = 2*M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      smp_two, smp_two_add, pairs, pairs, Finset.sum_range_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (hi (2*M:ℝ) (2*M+1)) (hi _ (2*M+2))]
    push_cast
    rw [show (2 * (M:ℝ) + 1 + 1) = 2 * M + 2 by ring]
    ring

theorem measurable_pairs {g : ℝ → ℝ} (hg : Measurable g) (M : ℕ) : Measurable (pairs g M) := by
  unfold pairs
  fun_prop

theorem pairs_le (r c : ℝ) (M : ℕ) : ∫⁻ y in Icc (0:ℝ) 1, ‖pairs (lg r c) M y‖ₑ ≤
    ∫⁻ u in Icc (0:ℝ) (2*M), maj (u - c) := by
  induction M with
  | zero => simp [pairs]
  | succ M ih =>
    have hm : Measurable (pairs (lg r c) M) := measurable_pairs (measurable_lg r c) M
    calc _ ≤ ∫⁻ y in Icc (0:ℝ) 1, (‖pairs (lg r c) M y‖ₑ +
          ‖(∫ u in (2*M:ℝ)..(2*M+2), lg r c u) - lg r c (2*M + y) - lg r c (2*M + 1 + 1 - y)‖ₑ) := by
          refine lintegral_mono fun y => ?_
          rw [pairs, Finset.sum_range_succ]
          exact eNorm_add_le _ _
      _ = _ := lintegral_add_left hm.eNorm _
      _ ≤ (∫⁻ u in Icc (0:ℝ) (2*M), maj (u - c)) + ∫⁻ u in Icc (2*M:ℝ) (2*M+2), maj (u - c) :=
          add_le_add ih (pair_le r c _)
      _ = _ := by
          rw [lint_add (by positivity) (by linarith) (fun u => maj (u - c))]
          congr 3
          push_cast; ring

/-- The bound for the whole quadrature error. -/
def errBound : ℝ≥0∞ := (∫⁻ s, maj s) + osc + osc

theorem errBound_ne_top : errBound ≠ ∞ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨lintegral_maj_ne_top, osc_ne_top⟩, osc_ne_top⟩

theorem err_le (r c : ℝ) (N : ℕ) :
    ∫⁻ y in Icc (0:ℝ) 1, ‖err (lg r c) N y‖ₑ ≤ errBound := by
  have hi := intervalIntegrable_lg r c
  have hP : ∀ M, ∫⁻ y in Icc (0:ℝ) 1, ‖pairs (lg r c) M y‖ₑ ≤ ∫⁻ s, maj s := fun M =>
    (pairs_le r c M).trans ((setLIntegral_le_lintegral _ _).trans
      (lintegral_sub_right_eq_self maj c).le)
  have hPm : ∀ M, Measurable fun y => ‖pairs (lg r c) M y‖ₑ := fun M =>
    (measurable_pairs (measurable_lg r c) M).eNorm
  have hlast : ∀ y ∈ Icc (0:ℝ) 1, ‖∫ u in (N:ℝ)..(smp N y), (lg r c u - lg r c (smp N y))‖ₑ ≤
      ∫⁻ u in Icc (N:ℝ) (N+1), ‖lg r c u - lg r c (smp N y)‖ₑ := fun y hy =>
    enorm_intervalIntegral_le (smp_mem N hy).1 (smp_mem N hy).2
  obtain ⟨M, hM | hM⟩ := N.even_or_odd'
  · calc _ ≤ ∫⁻ y in Icc (0:ℝ) 1, (‖pairs (lg r c) M y‖ₑ +
          ∫⁻ u in Icc (N:ℝ) (N+1), ‖lg r c u - lg r c (smp N y)‖ₑ) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
          rw [err]
          refine (eNorm_add_le _ _).trans (add_le_add (le_of_eq ?_) (hlast y hy))
          rw [← sum_eq_pairs hi, hM]
      _ = _ := lintegral_add_left (hPm M) _
      _ ≤ (∫⁻ s, maj s) + osc := add_le_add (hP M) (single_le r c N)
      _ ≤ _ := by
          rw [errBound]
          exact le_self_add
  · have hU : ∀ y, ‖(∫ u in (2*M:ℝ)..(2*M+1), lg r c u) - lg r c (smp (2*M) y)‖ₑ ≤
        ∫⁻ u in Icc (((2*M : ℕ):ℝ)) (((2*M : ℕ):ℝ)+1), ‖lg r c u - lg r c (smp (2*M) y)‖ₑ := by
      intro y
      have e : (∫ u in (2*M:ℝ)..(2*M+1), lg r c u) - lg r c (smp (2*M) y) =
          ∫ u in (2*M:ℝ)..(2*M+1), (lg r c u - lg r c (smp (2*M) y)) := by
        rw [intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const,
          intervalIntegral.integral_const]
        simp
      rw [e]
      push_cast
      exact enorm_intervalIntegral_le (by linarith) le_rfl
    have hUm : Measurable fun y => ‖(∫ u in (2*M:ℝ)..(2*M+1), lg r c u) -
        lg r c (smp (2*M) y)‖ₑ := by fun_prop
    calc _ ≤ ∫⁻ y in Icc (0:ℝ) 1, (‖pairs (lg r c) M y‖ₑ +
          ‖(∫ u in (2*M:ℝ)..(2*M+1), lg r c u) - lg r c (smp (2*M) y)‖ₑ +
          ∫⁻ u in Icc (N:ℝ) (N+1), ‖lg r c u - lg r c (smp N y)‖ₑ) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
          rw [err]
          refine (eNorm_add_le _ _).trans (add_le_add ?_ (hlast y hy))
          rw [hM, Finset.sum_range_succ, sum_eq_pairs hi]
          push_cast
          exact eNorm_add_le _ _
      _ = _ := by
          have hs : Measurable fun y => ‖pairs (lg r c) M y‖ₑ +
            ‖(∫ u in (2*M:ℝ)..(2*M+1), lg r c u) - lg r c (smp (2*M) y)‖ₑ := (hPm M).add hUm
          rw [lintegral_add_left hs, lintegral_add_left (hPm M)]
      _ ≤ (∫⁻ s, maj s) + osc + osc :=
          add_le_add (add_le_add (hP M) ((lintegral_mono fun y => hU y).trans
            (single_le r c (2*M)))) (single_le r c N)
      _ = _ := rfl

/-! ### The discrete and the continuous sums -/

/-- N g(b_N) - Σ_{n<N} g(b_n). -/
def disc (g : ℝ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  N * g (smp N y) - ∑ n ∈ Finset.range N, g (smp n y)

theorem disc_eq {g : ℝ → ℝ} (hi : ∀ p q, IntervalIntegrable g volume p q) (N : ℕ) (y : ℝ) :
    disc g N y = (smp N y * g (smp N y) - ∫ u in (0:ℝ)..(smp N y), g u) + err g N y := by
  have h1 : ∑ n ∈ Finset.range N, ∫ u in (n:ℝ)..(n+1), g u = ∫ u in (0:ℝ)..N, g u := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun n : ℕ => (n:ℝ)) (n := N) (fun k _ => hi _ _)
    simpa using this
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 N) (hi N (smp N y))
  unfold disc err
  rw [Finset.sum_sub_distrib, h1, intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, ← h2]
  simp only [smul_eq_mul]
  ring

/-- The primitive of log |u - (c + i r)|. -/
theorem integral_lg {r : ℝ} (hr : r ≠ 0) (c R : ℝ) : ∫ u in (0:ℝ)..R, lg r c u =
    (R - c) * lg r c R + c * lg r c 0 - R +
      r * (Real.arctan ((R - c) / r) + Real.arctan (c / r)) := by
  have hd : ∀ u, HasDerivAt (fun u => (u - c) * lg r c u - u + r * Real.arctan ((u - c) / r))
      (lg r c u) u := by
    intro u
    have hp : 0 < r ^ 2 + (u - c) ^ 2 := by positivity
    have h1 : HasDerivAt (fun u : ℝ => u - c) 1 u := (hasDerivAt_id u).sub_const c
    have h2 : HasDerivAt (fun u : ℝ => r ^ 2 + (u - c) ^ 2) (2 * (u - c)) u := by
      have := (h1.pow 2).const_add (r ^ 2)
      simpa using this
    have h3 : HasDerivAt (lg r c) (2 * (u - c) / (r ^ 2 + (u - c) ^ 2) / 2) u :=
      (h2.log hp.ne').div_const 2
    have h4 := (h1.div_const r).arctan.const_mul r
    refine (((h1.mul h3).sub (hasDerivAt_id u)).add h4).congr_deriv ?_
    have hq : 1 + ((u - c) / r) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (intervalIntegrable_lg r c 0 R)]
  have e : (0 - c) / r = -(c / r) := by ring
  rw [e, Real.arctan_neg]
  ring

/-- The contribution of a conjugate pair with imaginary parts ±v at horizontal distance r. -/
def pairF (r v u : ℝ) : ℝ := lg r v u / 2 + lg r (-v) u / 2 - lg 0 0 u

theorem intervalIntegrable_pairF (r v a b : ℝ) : IntervalIntegrable (pairF r v) volume a b :=
  (((intervalIntegrable_lg r v a b).div_const 2).add
    ((intervalIntegrable_lg r (-v) a b).div_const 2)).sub (intervalIntegrable_lg 0 0 a b)

/-- The sign in (5.11): R F(R) - ∫_0^R F ≤ 0. -/
theorem prim_nonpos {r : ℝ} (hr : r ≠ 0) (v : ℝ) {R : ℝ} (hR : 0 < R) :
    R * pairF r v R - ∫ u in (0:ℝ)..R, pairF r v u ≤ 0 := by
  have e0 : ∫ u in (0:ℝ)..R, lg 0 0 u = R * Real.log R - R := by
    simp only [lg_zero]
    rw [integral_log]; ring
  have e1 : ∫ u in (0:ℝ)..R, pairF r v u = (∫ u in (0:ℝ)..R, lg r v u) / 2 +
      (∫ u in (0:ℝ)..R, lg r (-v) u) / 2 - ∫ u in (0:ℝ)..R, lg 0 0 u := by
    unfold pairF
    rw [intervalIntegral.integral_sub (((intervalIntegrable_lg r v 0 R).div_const 2).add
      ((intervalIntegrable_lg r (-v) 0 R).div_const 2)) (intervalIntegrable_lg 0 0 0 R),
      intervalIntegral.integral_add ((intervalIntegrable_lg r v 0 R).div_const 2)
      ((intervalIntegrable_lg r (-v) 0 R).div_const 2), intervalIntegral.integral_div,
      intervalIntegral.integral_div]
  have e2 : lg r (-v) 0 = lg r v 0 := by unfold lg; congr 2; ring
  have h1 : v * (lg r v R - lg r (-v) R) ≤ 0 := by
    have p1 : 0 < r ^ 2 + (R - v) ^ 2 := by positivity
    have p2 : 0 < r ^ 2 + (R - -v) ^ 2 := by positivity
    rcases le_total 0 v with hv | hv
    · have : lg r v R ≤ lg r (-v) R := by
        unfold lg
        have := Real.log_le_log p1 (show r ^ 2 + (R - v) ^ 2 ≤ r ^ 2 + (R - -v) ^ 2 by nlinarith)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hv (by linarith)
    · have : lg r (-v) R ≤ lg r v R := by
        unfold lg
        have := Real.log_le_log p2 (show r ^ 2 + (R - -v) ^ 2 ≤ r ^ 2 + (R - v) ^ 2 by nlinarith)
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hv (by linarith)
  have h2 : 0 ≤ r * (Real.arctan ((R - v) / r) + Real.arctan ((R - -v) / r)) := by
    rcases lt_or_gt_of_ne hr with h | h
    · refine mul_nonneg_of_nonpos_of_nonpos h.le ?_
      have : Real.arctan ((R - v) / r) ≤ Real.arctan (-((R - -v) / r)) := by
        refine Real.arctan_strictMono.monotone ?_
        rw [← neg_div, div_le_div_right_of_neg h]
        linarith
      rw [Real.arctan_neg] at this
      linarith
    · refine mul_nonneg h.le ?_
      have : Real.arctan (-((R - -v) / r)) ≤ Real.arctan ((R - v) / r) := by
        refine Real.arctan_strictMono.monotone ?_
        rw [← neg_div, div_le_div_iff_of_pos_right h]
        linarith
      rw [Real.arctan_neg] at this
      linarith
  rw [e1, e0, integral_lg hr, integral_lg hr, e2, neg_div, Real.arctan_neg]
  unfold pairF
  rw [lg_zero]
  linarith

theorem err_pairF (r v : ℝ) (N : ℕ) (y : ℝ) : err (pairF r v) N y =
    err (lg r v) N y / 2 + err (lg r (-v)) N y / 2 - err (lg 0 0) N y := by
  have a1 := disc_eq (intervalIntegrable_pairF r v) N y
  have a2 := disc_eq (intervalIntegrable_lg r v) N y
  have a3 := disc_eq (intervalIntegrable_lg r (-v)) N y
  have a4 := disc_eq (intervalIntegrable_lg 0 0) N y
  have e1 : ∀ R : ℝ, ∫ u in (0:ℝ)..R, pairF r v u = (∫ u in (0:ℝ)..R, lg r v u) / 2 +
      (∫ u in (0:ℝ)..R, lg r (-v) u) / 2 - ∫ u in (0:ℝ)..R, lg 0 0 u := by
    intro R
    unfold pairF
    rw [intervalIntegral.integral_sub (((intervalIntegrable_lg r v 0 R).div_const 2).add
      ((intervalIntegrable_lg r (-v) 0 R).div_const 2)) (intervalIntegrable_lg 0 0 0 R),
      intervalIntegral.integral_add ((intervalIntegrable_lg r v 0 R).div_const 2)
      ((intervalIntegrable_lg r (-v) 0 R).div_const 2), intervalIntegral.integral_div,
      intervalIntegral.integral_div]
  have e2 : disc (pairF r v) N y = disc (lg r v) N y / 2 + disc (lg r (-v)) N y / 2 -
      disc (lg 0 0) N y := by
    unfold disc pairF
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    ring
  have e3 : pairF r v (smp N y) = lg r v (smp N y) / 2 + lg r (-v) (smp N y) / 2 -
      lg 0 0 (smp N y) := rfl
  rw [e1, e3] at a1
  linarith

/-- One conjugate pair, uniformly in N and in the pair. -/
theorem pair_bound {r : ℝ} (hr : r ≠ 0) (v : ℝ) (N : ℕ) :
    ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (disc (pairF r v) N y) ≤ 3 * errBound := by
  have half : ∀ a : ℝ, ‖a / 2‖ₑ ≤ ‖a‖ₑ := fun a => by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_div, abs_two]
    linarith [abs_nonneg a]
  have hp : ∀ y ∈ Icc (0:ℝ) 1, y ≠ 0 → ENNReal.ofReal (disc (pairF r v) N y) ≤
      ‖err (lg r v) N y‖ₑ + ‖err (lg r (-v)) N y‖ₑ + ‖err (lg 0 0) N y‖ₑ := by
    intro y hy hy0
    have hpos : 0 < smp N y := by
      rcases N.eq_zero_or_pos with h | h
      · subst h
        have : smp 0 y = y := by simp [smp]
        rw [this]
        exact lt_of_le_of_ne hy.1 (Ne.symm hy0)
      · have : (0:ℝ) < N := by exact_mod_cast h
        exact this.trans_le (smp_mem N hy).1
    calc ENNReal.ofReal (disc (pairF r v) N y) ≤ ENNReal.ofReal (err (pairF r v) N y) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [disc_eq (intervalIntegrable_pairF r v)]
          linarith [prim_nonpos hr v hpos]
      _ ≤ ‖err (pairF r v) N y‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ _ := by
          rw [err_pairF]
          refine (eNorm_sub_le).trans (add_le_add ((eNorm_add_le _ _).trans
            (add_le_add (half _) (half _))) le_rfl)
  have hm : ∀ c d : ℝ, AEMeasurable (fun y => ‖err (lg c d) N y‖ₑ)
      (volume.restrict (Icc (0:ℝ) 1)) := by
    intro c d
    have e : (fun y => ‖err (lg c d) N y‖ₑ) = fun y => ‖disc (lg c d) N y -
        (smp N y * lg c d (smp N y) - ∫ u in (0:ℝ)..(smp N y), lg c d u)‖ₑ := by
      ext y
      rw [disc_eq (intervalIntegrable_lg c d)]
      congr 1
      ring
    rw [e]
    have h1 : Continuous fun R : ℝ => ∫ u in (0:ℝ)..R, lg c d u :=
      intervalIntegral.continuous_primitive (intervalIntegrable_lg c d) 0
    have h2 : Measurable fun y => ∫ u in (0:ℝ)..(smp N y), lg c d u :=
      h1.measurable.comp (measurable_smp N)
    have h3 : Measurable (disc (lg c d) N) := by unfold disc; fun_prop
    exact ((h3.sub (((measurable_smp N).mul ((measurable_lg c d).comp (measurable_smp N))).sub
      h2)).eNorm).aemeasurable
  calc _ ≤ ∫⁻ y in Icc (0:ℝ) 1, (‖err (lg r v) N y‖ₑ + ‖err (lg r (-v)) N y‖ₑ +
        ‖err (lg 0 0) N y‖ₑ) := by
        refine setLIntegral_mono_ae' measurableSet_Icc ?_
        filter_upwards [Measure.ae_ne volume (0:ℝ)] with y hy0 hy
        exact hp y hy hy0
    _ = _ := by
        have hs : AEMeasurable (fun y => ‖err (lg r v) N y‖ₑ + ‖err (lg r (-v)) N y‖ₑ)
          (volume.restrict (Icc (0:ℝ) 1)) := (hm r v).add (hm r (-v))
        rw [lintegral_add_left' hs, lintegral_add_left' (hm r v)]
    _ ≤ errBound + errBound + errBound :=
        add_le_add (add_le_add (err_le _ _ _) (err_le _ _ _)) (err_le _ _ _)
    _ = 3 * errBound := by ring

#print axioms pair_bound
end XXZ.AnnalsGibbs.TBA.LogQuad
end
