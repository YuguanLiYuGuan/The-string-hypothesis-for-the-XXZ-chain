import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniqueness in the logarithmic energy bound on the circle, as used in §6 of the
arithmetic notes. We use normalized Haar measure on the additive circle of period T.
The function x ↦ x.toCircle identifies it with the complex unit circle.
The assumptions of integrability and almost-everywhere distinct pairs are explicit
because the real logarithm in Lean takes value zero at zero. -/

noncomputable section
open MeasureTheory AddCircle Filter Topology
open scoped ComplexConjugate Real
namespace XXZ.Arithmetic
variable {T : ℝ} [hT : Fact (0 < T)]

/-- The logarithm of the chord length, on pairs of points of the circle. -/
def circleLogDist (x : AddCircle T × AddCircle T) : ℝ :=
  Real.log ‖(x.1.toCircle : ℂ) - (x.2.toCircle : ℂ)‖

private def ratio (x : AddCircle T × AddCircle T) : ℂ :=
  (x.1.toCircle : ℂ) * conj (x.2.toCircle : ℂ)

omit hT in
private theorem ratio_norm (x : AddCircle T × AddCircle T) : ‖ratio x‖ = 1 := by
  rw [ratio, norm_mul, Complex.norm_conj, Circle.norm_coe, Circle.norm_coe, one_mul]

omit hT in
private theorem ratio_cont : Continuous (ratio (T := T)) := by
  have ht : Continuous (fun x : AddCircle T => (x.toCircle : ℂ)) :=
    continuous_induced_dom.comp continuous_toCircle
  exact (ht.comp continuous_fst).mul (ht.comp continuous_snd).star

private def negLog (r : ℝ) (x : AddCircle T × AddCircle T) : ℝ :=
  -Real.log ‖1 - (r : ℂ) * ratio x‖

omit hT in
private theorem norm_ratio_mul {r : ℝ} (hr : 0 < r) (x : AddCircle T × AddCircle T) :
    ‖(r : ℂ) * ratio x‖ = r := by
  rw [norm_mul, ratio_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

omit hT in
private theorem negLog_cont {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Continuous (negLog (T := T) r) := by
  unfold negLog
  refine ((continuous_const.sub (continuous_const.mul ratio_cont)).norm.log ?_).neg
  intro x
  apply norm_ne_zero_iff.mpr
  apply sub_ne_zero.mpr
  intro he
  change (1 : ℂ) = (r : ℂ) * ratio x at he
  have hn := congrArg norm he
  rw [norm_one, norm_ratio_mul hr] at hn
  exact hr'.ne hn.symm

private theorem negLog_bound {r : ℝ} (hr : 0 < r)
    {x : AddCircle T × AddCircle T} (hx : x.1 ≠ x.2) :
    negLog r x + circleLogDist x ≤ -Real.log r / 2 := by
  have h1 : 0 < ‖(x.1.toCircle : ℂ) - (x.2.toCircle : ℂ)‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    exact fun he => hx (injective_toCircle hT.out.ne' (Circle.coe_inj.mp he))
  have h2 : r * ‖(x.1.toCircle : ℂ) - (x.2.toCircle : ℂ)‖ ^ 2 ≤
      ‖1 - (r : ℂ) * ratio x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Circle.norm_coe,
      Circle.norm_coe, Complex.normSq_one, Complex.normSq_eq_norm_sq, norm_ratio_mul hr,
      one_mul, Complex.conj_re, Complex.re_ofReal_mul, ratio]
    nlinarith [sq_nonneg (1-r)]
  have hlog := Real.log_le_log (mul_pos hr (pow_pos h1 2)) h2
  rw [Real.log_mul hr.ne' (pow_pos h1 2).ne', Real.log_pow, Real.log_pow] at hlog
  unfold negLog circleLogDist
  push_cast at hlog
  linarith

private def summand (r : ℝ) (n : ℕ) (x : AddCircle T × AddCircle T) : ℝ :=
  (((r : ℂ) * ratio x) ^ n / (n : ℂ)).re

omit hT in
private theorem negLog_series {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (μ : Measure (AddCircle T)) [IsProbabilityMeasure μ] :
    HasSum (fun n => ∫ x, summand r n x ∂μ.prod μ) (∫ x, negLog r x ∂μ.prod μ) := by
  refine hasSum_integral_of_dominated_convergence (fun n _ => r ^ n) ?_ ?_ ?_ ?_ ?_
  · intro n
    have hf : Continuous (summand (T := T) r n) :=
      Complex.continuous_re.comp (((continuous_const.mul ratio_cont).pow n).div_const _)
    exact hf.aestronglyMeasurable
  · intro n
    filter_upwards with x
    unfold summand
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_pow, norm_ratio_mul hr, Complex.norm_natCast]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact div_le_self (by positivity) (by exact_mod_cast hn)
  · exact ae_of_all _ fun _ => summable_geometric_of_lt_one hr.le hr'
  · exact integrable_const _
  · filter_upwards with x
    have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log
      (z := (r : ℂ) * ratio x) (by rw [norm_ratio_mul hr]; exact hr'))
    rw [Complex.neg_re, Complex.log_re] at h
    exact h

omit hT in
private theorem pow_toCircle (x : AddCircle T) (n : ℕ) :
    (x.toCircle : ℂ) ^ n = fourier (n : ℤ) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, fourier_add, fourier_one]

private theorem summand_integral (r : ℝ) (n : ℕ) (μ : Measure (AddCircle T))
    [IsProbabilityMeasure μ] :
    (∫ x, summand r n x ∂μ.prod μ) =
      r ^ n * ‖∫ x, fourier (n : ℤ) x ∂μ‖ ^ 2 / (n : ℝ) := by
  let f : C(AddCircle T, ℂ) := fourier (n : ℤ)
  have fe : ∀ x : AddCircle T × AddCircle T, summand r n x =
      r ^ n * (f x.1 * conj (f x.2)).re / (n : ℝ) := by
    intro x
    unfold summand ratio
    rw [mul_pow, mul_pow, ← map_pow, pow_toCircle, pow_toCircle, ← Complex.ofReal_natCast,
      Complex.div_ofReal_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hc : Continuous (fun x : AddCircle T × AddCircle T => f x.1 * conj (f x.2)) :=
    (f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd).star
  have hi := hc.integrable_of_hasCompactSupport (μ := μ.prod μ) (HasCompactSupport.of_compactSpace _)
  have he := integral_re hi
  simp only [RCLike.re_to_complex] at he
  simp_rw [fe]
  rw [integral_div, integral_const_mul, he,
    integral_prod_mul (fun x => f x) (fun y => conj (f y)), integral_conj, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A nonnegative logarithmic energy forces each positive Fourier mode to vanish. -/
theorem circle_fourier_zero (μ : Measure (AddCircle T)) [IsProbabilityMeasure μ]
    (hdiag : ∀ᵐ x ∂μ.prod μ, x.1 ≠ x.2)
    (hint : Integrable circleLogDist (μ.prod μ))
    (he : 0 ≤ ∫ x, circleLogDist x ∂μ.prod μ)
    (n : ℕ) (hn : 0 < n) :
    (∫ x, fourier (n : ℤ) x ∂μ) = 0 := by
  let d := ‖∫ x, fourier (n : ℤ) x ∂μ‖ ^ 2
  have hbound : ∀ r : ℝ, 0 < r → r < 1 → r ^ n * d / n ≤ -Real.log r / 2 := by
    intro r hr hr'
    have hseries := negLog_series hr hr' μ
    have hpos : ∀ j : ℕ, j ≠ n → 0 ≤ ∫ x, summand r j x ∂μ.prod μ := by
      intro j _
      rw [summand_integral]
      positivity
    have hl := hseries.summable.le_tsum n hpos
    rw [hseries.tsum_eq, summand_integral] at hl
    have hi := (negLog_cont hr hr').integrable_of_hasCompactSupport (μ := μ.prod μ)
      (HasCompactSupport.of_compactSpace _)
    have hh : (∫ x, negLog r x + circleLogDist x ∂μ.prod μ) ≤
        ∫ _ : AddCircle T × AddCircle T, -Real.log r / 2 ∂μ.prod μ :=
      integral_mono_ae (hi.add hint) (integrable_const _) (hdiag.mono fun _ hx => negLog_bound hr hx)
    rw [integral_add hi hint, integral_const] at hh
    simp only [probReal_univ, one_smul] at hh
    exact hl.trans ((le_add_of_nonneg_right he).trans hh)
  have ht : Tendsto (fun r : ℝ => r ^ n * d / n) (𝓝[<] 1) (𝓝 (1 ^ n * d / n)) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow n |>.mul tendsto_const_nhds).div_const _
  have ht' : Tendsto (fun r : ℝ => -Real.log r / 2) (𝓝[<] 1) (𝓝 (-Real.log 1 / 2)) :=
    ((Real.continuousAt_log one_ne_zero).continuousWithinAt.tendsto.neg).div_const _
  have hh := le_of_tendsto_of_tendsto ht ht' (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hbound r hr.1 hr.2)
  simp only [one_pow, one_mul, Real.log_one, neg_zero, zero_div] at hh
  have hdn : d ≤ 0 := by simpa using (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp hh
  by_contra hne
  have hpos : 0 < d := pow_pos (norm_pos_iff.mpr hne) 2
  exact (not_lt.mpr hdn) hpos

private theorem continuous_intCircle (μ : Measure (AddCircle T)) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(AddCircle T, ℂ) => ∫ x, f x ∂μ) := by
  suffices LipschitzWith 1 (fun f : C(AddCircle T, ℂ) => ∫ x, f x ∂μ) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all _ (fun x => (f - g).norm_coe_le_norm x))
  simpa using h

/-- A probability on the circle is uniquely determined by all its Fourier integrals. -/
theorem circle_ext (μ ν : Measure (AddCircle T)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n : ℤ, (∫ x, fourier n x ∂μ) = ∫ x, fourier n x ∂ν) : μ = ν := by
  let E : Set C(AddCircle T, ℂ) := {f | (∫ x, f x ∂μ) = ∫ x, f x ∂ν}
  have hE : IsClosed E := isClosed_eq (continuous_intCircle μ) (continuous_intCircle ν)
  have hsub : (Submodule.span ℂ (Set.range (@fourier T)) : Set C(AddCircle T, ℂ)) ⊆ E := by
    intro f hf
    change (∫ x, f x ∂μ) = ∫ x, f x ∂ν
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, rfl⟩ := hg
      exact h n
    | zero => simp
    | add f g _ _ h₁ h₂ =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        h₁, h₂]
    | smul a f _ h₁ =>
      simp only [ContinuousMap.smul_apply, integral_smul, h₁]
  have htop := closure_minimal hsub hE
  rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top] at htop
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(AddCircle T, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hg : g ∈ E := htop (Submodule.mem_top)
  change (∫ x, (f x : ℂ) ∂μ) = ∫ x, (f x : ℂ) ∂ν at hg
  rw [integral_complex_ofReal, integral_complex_ofReal] at hg
  exact Complex.ofReal_injective hg

/-- Nonnegative energy and finite logarithmic integral on almost surely distinct
pairs determine the normalized Haar probability measure. -/
theorem circle_eq_haar (μ : Measure (AddCircle T)) [IsProbabilityMeasure μ]
    (hdiag : ∀ᵐ x ∂μ.prod μ, x.1 ≠ x.2)
    (hint : Integrable circleLogDist (μ.prod μ))
    (he : 0 ≤ ∫ x, circleLogDist x ∂μ.prod μ) :
    μ = AddCircle.haarAddCircle := by
  apply circle_ext
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hn hT.out)]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact circle_fourier_zero μ hdiag hint he m (by omega)
  · simp_rw [fourier_neg, integral_conj]
    rw [circle_fourier_zero μ hdiag hint he m (by omega), map_zero]

end XXZ.Arithmetic
