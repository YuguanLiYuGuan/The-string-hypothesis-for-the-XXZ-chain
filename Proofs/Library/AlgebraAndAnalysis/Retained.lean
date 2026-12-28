import XXZ.PhaseFourGAngleEntryFinal
import XXZ.PhaseFourEven
import XXZ.Paper93BMeasure
import XXZ.Paper93BFluctLaw

/-! 93B, Theorem 8.6, last averaging step. The contribution of a single
retained group splits into two terms whose limits may depend on the
subsequence. No uniformity over groups and no convergence for discarded
groups is assumed. The group weight is represented by counting the lines.
Source: Mathlib v4.36.0, Analysis/SpecialFunctions/Exp,
Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero. -/
noncomputable section
open Filter Set Real Finset
open scoped Topology
namespace XXZ.Paper93B.Rational
open Step70 Step70.Angles Step33

theorem exceptional (a C : ℝ) (hc : 0 ≤ C) (d : ℕ) {f : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ f n) (hf : ∀ᶠ n in atTop,
      f n ≤ (n:ℝ)^d * exp (-√(n:ℝ))) :
    Tendsto (fun n : ℕ => (C*log (2*(n:ℝ)) + |a|)*f n) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*(d+1))).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2*C+|a|)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*n)
    exact mul_nonneg (by positivity) (h0 n)
  filter_upwards [hf,eventually_ge_atTop 1] with n hfn hn
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : C*log (2*(n:ℝ)) + |a| ≤ (2*C+|a|)*n := by
    nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by positivity : 0 < (2:ℝ)*n)) hc, mul_le_mul_of_nonneg_left hi (abs_nonneg a)]
  refine (mul_le_mul hh hfn (h0 n) (by positivity)).trans_eq ?_
  simp only [Function.comp_apply]
  rw [pow_mul,Real.sq_sqrt (Nat.cast_nonneg _),pow_succ]
  ring

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]

theorem retained (E : ∀ n, Finset (Ω n)) (d : ℕ)
    (discard : ∀ᶠ n in atTop, fraction (E n) ≤ (n:ℝ)^d * exp (-√(n:ℝ)))
    (f g : ∀ n, Ω n → ℝ) {C a : ℝ} (hc : 0 ≤ C)
    (price : ∀ᶠ n in atTop, ∀ i, |f n i| + |g n i| ≤ C*log (2*n))
    (extract : ∀ m : ℕ → ℕ, StrictMono m → ∀ i : ∀ n, Ω (m n), (∀ n, i n ∉ E (m n)) →
      ∃ (j : ℕ → ℕ) (u v : ℝ), StrictMono j ∧ u+v = a ∧
        Tendsto (fun r => f (m (j r)) (i (j r))) atTop (𝓝 u) ∧
        Tendsto (fun r => g (m (j r)) (i (j r))) atTop (𝓝 v)) :
    Tendsto (fun n => branchMean (fun i => f n i + g n i)) atTop (𝓝 a) := by
  have ht := exceptional a C hc d (f:=fun n => fraction (E n))
    (by intro n;unfold fraction;positivity) discard
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : ∀ᶠ n in atTop, ∀ i, i ∉ E n → |f n i + g n i - a| ≤ ε/2 := by
    by_contra! h
    obtain ⟨m,hm,he⟩ := extraction_of_frequently_atTop h
    choose i hi hb using he
    obtain ⟨j,u,v,_,he,hf,hg⟩ := extract m hm i hi
    have hv := hf.add hg
    rw [he] at hv
    obtain ⟨r,hr⟩ := (Metric.tendsto_nhds.mp hv _ (half_pos hε)).exists
    rw [Real.dist_eq] at hr
    exact (hb (j r)).not_ge hr.le
  filter_upwards [price,hu,ht.eventually (gt_mem_nhds (half_pos hε))] with n hn hM he
  rw [Real.dist_eq]
  have hb := branchMean_bound (fun i => f n i + g n i) a
    (fun i => (abs_add_le _ _).trans (hn i)) (half_pos hε).le (E n) hM
  exact hb.trans_lt ((add_lt_add_right he _).trans_eq (add_halves ε))

theorem irrational {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational a) :
    Tendsto (fun n => Gfinite n a) atTop
      (𝓝 (-2*log (sin (π*a)) + detIntegral a (ordinaryRow a))) := by
  rw [detIntegral_G ha hi]
  exact Joint.irrational ⟨ha.1,by linarith [ha.2]⟩ hi

theorem extend (h : ∀ p s : ℕ, 0 < p → 2*p < s → p.Coprime s →
      Tendsto (fun n => Gfinite n (p/(s:ℝ))) atTop (𝓝 (rationalDetValue p s))) :
    FixedRational := by
  have h₁ (a : ℚ) (ha : (a:ℝ) ∈ Ioo (0:ℝ) (1/2)) :
      Tendsto (fun n => Gfinite n a) atTop (𝓝 (G a)) := by
    have hd : 0 < (a.den:ℝ) := by exact_mod_cast a.pos
    have he : (a:ℝ) = (a.num.natAbs:ℝ)/a.den := by
      have h' := ha.1
      rw [Rat.cast_def] at h' ⊢
      rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos ((div_pos_iff_of_pos_right hd).mp h')]
    rw [he] at ha ⊢
    have hp : 0 < a.num.natAbs := by
      exact_mod_cast (div_pos_iff_of_pos_right hd).mp ha.1
    have hs : 2*a.num.natAbs < a.den := by
      have hb := (div_lt_iff₀ hd).mp ha.2
      exact_mod_cast (by linarith : 2*(a.num.natAbs:ℝ) < a.den)
    rw [←rationalDetValue_eq_G hp (by omega) a.reduced]
    exact h _ _ hp hs a.reduced
  intro a ha
  rcases lt_trichotomy (a:ℝ) (1/2) with h|h|h
  · exact h₁ a ⟨ha.1,h⟩
  · rw [h,G_half]
    have hh (n : ℕ) : Gfinite n (1/2) = 0 := by
      rw [Gfinite,traceValue,point,←div_eq_mul_one_div,cos_pi_div_two,mul_zero,
        div_self (Arithmetic.Near.value_pos _ _).ne',log_one,zero_div]
    simp only [hh]
    exact tendsto_const_nhds
  · have ht := h₁ (1-a) (by push_cast;exact ⟨by linarith [ha.2],by linarith⟩)
    simpa only [Rat.cast_sub,Rat.cast_one,Reflect.trace,G_reflect ha.2.le] using ht

end XXZ.Paper93B.Rational
end
