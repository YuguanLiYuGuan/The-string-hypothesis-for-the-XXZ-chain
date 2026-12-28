import AnnalsGibbs.ClaudeTBAQuad
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
The identity (5.11) in the proof of Lemma 5.3 (10_axisroots.tex:104-116).

A conjugate pair x' ± iv, v ≥ 0, contributes F(u) = ½ log|u - ζ| + ½ log|u + ζ| - log u to the function f_x(u), up to a constant,
with ζ = v + i|x - x'|.  Here uF'(u) = Re(ζ²/(u² - ζ²)), and
  R F(R) - ∫_0^R F = ½ Re(ζ log((R-ζ)/(R+ζ))) - (π/2) Im ζ ≤ 0.
The ratio has modulus at most one, and for Im ζ > 0 its argument increases from -π at R = 0 to zero, so that the logarithm is the
principal one.  For real ζ the limit is (ζ/2) log|(R-ζ)/(R+ζ)|.  A source at infinity contributes F = -log u, with the value -R.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.LogQuad

/-- ζ = v + ir with r = |x - x'|. -/
def zt (r v : ℝ) : ℂ := v + r * Complex.I

@[simp] theorem zt_re (r v : ℝ) : (zt r v).re = v := by simp [zt]
@[simp] theorem zt_im (r v : ℝ) : (zt r v).im = r := by simp [zt]

theorem log_norm_sub (r c u : ℝ) : Real.log ‖(u:ℂ) - zt r c‖ = lg r c u := by
  have h : ‖(u:ℂ) - zt r c‖ = √(r ^ 2 + (u - c) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zt_re, zt_im]
    ring
  rw [h, Real.log_sqrt (by positivity)]
  rfl

theorem log_norm_add (r c u : ℝ) : Real.log ‖(u:ℂ) + zt r c‖ = lg r (-c) u := by
  have h : ‖(u:ℂ) + zt r c‖ = √(r ^ 2 + (u - -c) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zt_re, zt_im]
    ring
  rw [h, Real.log_sqrt (by positivity)]
  rfl

/-- F(u) = ½ log|u - ζ| + ½ log|u + ζ| - log u (10_axisroots.tex:105-108). -/
theorem pairF_eq (r v u : ℝ) : pairF r v u =
    Real.log ‖(u:ℂ) - zt r v‖ / 2 + Real.log ‖(u:ℂ) + zt r v‖ / 2 - Real.log u := by
  rw [log_norm_sub, log_norm_add, ← lg_zero]; rfl

/-- The pair x' ± iv contributes to the potential at x + iu the function ½ log|u - ζ| + ½ log|u + ζ| for each unit of mass. -/
theorem pair_norm (x x' v u : ℝ) :
    (Real.log ‖((x:ℂ) + u * Complex.I) - (x' + v * Complex.I)‖ +
      Real.log ‖((x:ℂ) + u * Complex.I) - (x' - v * Complex.I)‖) / 2 =
      Real.log ‖(u:ℂ) - zt |x - x'| v‖ / 2 + Real.log ‖(u:ℂ) + zt |x - x'| v‖ / 2 := by
  have h : ∀ c : ℝ, Real.log ‖((x:ℂ) + u * Complex.I) - (x' + c * Complex.I)‖ = lg |x - x'| c u := fun c => by
    have h1 : ‖((x:ℂ) + u * Complex.I) - (x' + c * Complex.I)‖ = √(|x - x'| ^ 2 + (u - c) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, sq_abs]
      congr 1
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [h1, Real.log_sqrt (by positivity)]
    rfl
  have h2 := h (-v)
  rw [log_norm_sub, log_norm_add, h v, ← h2]
  push_cast
  ring_nf

/-- uF'(u) = Re(ζ²/(u² - ζ²)). -/
theorem pairF_deriv {r v u : ℝ} (hu : 0 < u) (h1 : (u:ℂ) - zt r v ≠ 0) (h2 : (u:ℂ) + zt r v ≠ 0) :
    HasDerivAt (pairF r v) ((zt r v ^ 2 / ((u:ℂ) ^ 2 - zt r v ^ 2)).re / u) u := by
  have key : ∀ c : ℝ, r ^ 2 + (u - c) ^ 2 ≠ 0 → HasDerivAt (lg r c) ((u - c) / (r ^ 2 + (u - c) ^ 2)) u := fun c hc => by
    have e1 : HasDerivAt (fun u : ℝ => r ^ 2 + (u - c) ^ 2) (2 * (u - c)) u := by
      simpa using (((hasDerivAt_id u).sub_const c).pow 2).const_add (r ^ 2)
    exact ((e1.log hc).div_const 2).congr_deriv (by ring)
  have n1 : r ^ 2 + (u - v) ^ 2 ≠ 0 := fun h => h1 (by
    have a : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg (u - v)]
    have b : u - v = 0 := by nlinarith [sq_nonneg r, sq_nonneg (u - v)]
    refine Complex.ext ?_ ?_ <;> simp [a, b])
  have n2 : r ^ 2 + (u - -v) ^ 2 ≠ 0 := fun h => h2 (by
    have a : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg (u - -v)]
    have b : u - -v = 0 := by nlinarith [sq_nonneg r, sq_nonneg (u - -v)]
    refine Complex.ext ?_ ?_
    · simp only [Complex.add_re, Complex.ofReal_re, zt_re, Complex.zero_re]; linarith
    · simp [a])
  have h3 : HasDerivAt (lg 0 0) (1/u) u := by
    have e : lg 0 0 = Real.log := funext lg_zero
    rw [e, one_div]; exact Real.hasDerivAt_log hu.ne'
  have h4 := (((key v n1).div_const 2).add ((key (-v) n2).div_const 2)).sub h3
  refine HasDerivAt.congr_deriv (f := pairF r v) h4 ?_
  have e1 : zt r v ^ 2 / ((u:ℂ) ^ 2 - zt r v ^ 2) = u * (((u:ℂ) - zt r v)⁻¹ + ((u:ℂ) + zt r v)⁻¹) / 2 - 1 := by
    have h5 : (u:ℂ) ^ 2 - zt r v ^ 2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero h2 h1
    field_simp
    ring
  have q1 : (((u:ℂ) - zt r v)⁻¹).re = (u - v) / (r ^ 2 + (u - v) ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zt_re, zt_im]
    congr 1; ring
  have q2 : (((u:ℂ) + zt r v)⁻¹).re = (u - -v) / (r ^ 2 + (u - -v) ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zt_re, zt_im]
    congr 1 <;> ring
  have e2 : (zt r v ^ 2 / ((u:ℂ) ^ 2 - zt r v ^ 2)).re =
      u * ((u - v) / (r ^ 2 + (u - v) ^ 2) + (u - -v) / (r ^ 2 + (u - -v) ^ 2)) / 2 - 1 := by
    rw [e1, ← q1, ← q2, Complex.sub_re, Complex.one_re, show (2:ℂ) = ((2:ℝ) : ℂ) by norm_num, Complex.div_ofReal_re,
      Complex.re_ofReal_mul, Complex.add_re]
  rw [e2]
  field_simp

/-! ### The ratio (R - ζ)/(R + ζ) -/

/-- For Im ζ > 0 the argument of R - ζ is arctan((R-v)/r) - π/2. -/
theorem polar_sub {r : ℝ} (hr : 0 < r) (v R : ℝ) :
    (R:ℂ) - zt r v = ‖(R:ℂ) - zt r v‖ * Complex.exp ((Real.arctan ((R - v) / r) - π/2 : ℝ) * Complex.I) := by
  have h0 : ‖(R:ℂ) - zt r v‖ = √(r ^ 2 + (R - v) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zt_re, zt_im]
    ring
  have h1 : √(1 + ((R - v) / r) ^ 2) = √(r ^ 2 + (R - v) ^ 2) / r := by
    rw [show 1 + ((R - v) / r) ^ 2 = (r ^ 2 + (R - v) ^ 2) / r ^ 2 by field_simp, Real.sqrt_div (by positivity),
      Real.sqrt_sq hr.le]
  have h2 : 0 < √(r ^ 2 + (R - v) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [h0, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.sin_arctan, Real.cos_arctan, h1]
  refine Complex.ext ?_ ?_
  · simp only [Complex.sub_re, Complex.ofReal_re, zt_re, Complex.re_ofReal_mul, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    field_simp
    ring
  · simp only [Complex.sub_im, Complex.ofReal_im, zt_im, Complex.im_ofReal_mul, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re]
    field_simp
    ring

/-- For Im ζ > 0 the argument of R + ζ is π/2 - arctan((R+v)/r). -/
theorem polar_add {r : ℝ} (hr : 0 < r) (v R : ℝ) :
    (R:ℂ) + zt r v = ‖(R:ℂ) + zt r v‖ * Complex.exp ((π/2 - Real.arctan ((R + v) / r) : ℝ) * Complex.I) := by
  have h := congrArg (starRingEnd ℂ) (polar_sub hr (-v) R)
  have e : (starRingEnd ℂ) ((R:ℂ) - zt r (-v)) = (R:ℂ) + zt r v := by
    refine Complex.ext ?_ ?_ <;> simp
  have e2 : ‖(R:ℂ) - zt r (-v)‖ = ‖(R:ℂ) + zt r v‖ := by rw [← e, Complex.norm_conj]
  rw [map_mul, e, e2, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I] at h
  rw [sub_neg_eq_add] at h
  refine h.trans ?_
  congr 2
  push_cast; ring

theorem sub_zt_ne {r : ℝ} (hr : 0 < r) (v R : ℝ) : (R:ℂ) - zt r v ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; exact hr.ne' this

theorem add_zt_ne {r : ℝ} (hr : 0 < r) (v R : ℝ) : (R:ℂ) + zt r v ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; exact hr.ne' this

theorem arctan_sum {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (v : ℝ) :
    0 < Real.arctan ((R - v) / r) + Real.arctan ((R + v) / r) := by
  have h : Real.arctan (-((R + v) / r)) < Real.arctan ((R - v) / r) := by
    refine Real.arctan_strictMono ?_
    rw [← neg_div, div_lt_div_iff_of_pos_right hr]
    linarith
  rw [Real.arctan_neg] at h
  linarith

/-- "The ratio has modulus at most one and argument in [-π,0], starting at -π": for Im ζ = r > 0 the argument of (R-ζ)/(R+ζ) is
arctan((R-v)/r) + arctan((R+v)/r) - π, which lies in (-π,0) for R > 0. -/
theorem ratio_arg {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (v : ℝ) :
    (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v)).arg = Real.arctan ((R - v) / r) + Real.arctan ((R + v) / r) - π := by
  have h1 := polar_sub hr v R
  have h2 := polar_add hr v R
  have n1 := norm_pos_iff.2 (sub_zt_ne hr v R)
  have n2 := norm_pos_iff.2 (add_zt_ne hr v R)
  have e : ((R:ℂ) - zt r v) / ((R:ℂ) + zt r v) = ((‖(R:ℂ) - zt r v‖ / ‖(R:ℂ) + zt r v‖ : ℝ) : ℂ) *
      Complex.exp ((Real.arctan ((R - v) / r) + Real.arctan ((R + v) / r) - π : ℝ) * Complex.I) := by
    rw [h1, h2]
    simp only [norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [mul_div_mul_comm, ← Complex.exp_sub]
    push_cast
    congr 2
    ring
  have b1 := arctan_sum hr hR v
  have b2 := Real.arctan_lt_pi_div_two ((R - v) / r)
  have b3 := Real.arctan_lt_pi_div_two ((R + v) / r)
  rw [e, Complex.arg_real_mul _ (div_pos n1 n2), Complex.arg_exp_mul_I, toIocMod_eq_self]
  rw [mem_Ioc]
  constructor
  · linarith
  · linarith [Real.pi_pos]

theorem ratio_arg_mem {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (v : ℝ) :
    (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v)).arg ∈ Ioo (-π) 0 := by
  rw [ratio_arg hr hR v, mem_Ioo]
  have b1 := arctan_sum hr hR v
  have b2 := Real.arctan_lt_pi_div_two ((R - v) / r)
  have b3 := Real.arctan_lt_pi_div_two ((R + v) / r)
  constructor <;> linarith

/-- The argument starts at -π. -/
theorem ratio_arg_zero {r : ℝ} (hr : 0 < r) (v : ℝ) :
    Tendsto (fun R : ℝ => (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v)).arg) (𝓝[>] 0) (𝓝 (-π)) := by
  have h : Tendsto (fun R : ℝ => Real.arctan ((R - v) / r) + Real.arctan ((R + v) / r) - π) (𝓝 0) (𝓝 (-π)) := by
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    rw [zero_sub, zero_add, neg_div, Real.arctan_neg]; ring
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (ratio_arg hr hR v).symm

/-- The argument of the ratio increases with R and tends to zero. -/
theorem ratio_arg_mono {r : ℝ} (hr : 0 < r) (v : ℝ) :
    StrictMonoOn (fun R : ℝ => (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v)).arg) (Ioi 0) ∧
      Tendsto (fun R : ℝ => (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v)).arg) atTop (𝓝 0) := by
  constructor
  · intro R hR R' hR' h
    beta_reduce
    rw [ratio_arg hr hR v, ratio_arg hr hR' v]
    have a1 := Real.arctan_strictMono (show (R - v) / r < (R' - v) / r from (div_lt_div_iff_of_pos_right hr).2 (by linarith))
    have a2 := Real.arctan_strictMono (show (R + v) / r < (R' + v) / r from (div_lt_div_iff_of_pos_right hr).2 (by linarith))
    linarith
  · have h1 : ∀ c : ℝ, Tendsto (fun R : ℝ => Real.arctan ((R + c) / r)) atTop (𝓝 (π/2)) := fun c =>
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        ((tendsto_atTop_add_const_right _ c tendsto_id).atTop_div_const hr)
    have h2 := ((h1 (-v)).add (h1 v)).sub_const π
    rw [add_halves, sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [ratio_arg hr hR v, sub_eq_add_neg R v]

/-- The modulus of the ratio is at most one for Re ζ ≥ 0. -/
theorem ratio_norm {v : ℝ} (hv : 0 ≤ v) (r : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ‖((R:ℂ) - zt r v) / ((R:ℂ) + zt r v)‖ ≤ 1 := by
  rw [norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zt_re, zt_im]
  nlinarith [mul_nonneg hv hR]

/-! ### The identity (5.11) -/

theorem integral_pairF (r v R : ℝ) : ∫ u in (0:ℝ)..R, pairF r v u = (∫ u in (0:ℝ)..R, lg r v u) / 2 +
    (∫ u in (0:ℝ)..R, lg r (-v) u) / 2 - (R * Real.log R - R) := by
  have e0 : ∫ u in (0:ℝ)..R, lg 0 0 u = R * Real.log R - R := by
    simp only [lg_zero]
    rw [integral_log]; ring
  unfold pairF
  rw [intervalIntegral.integral_sub (((intervalIntegrable_lg r v 0 R).div_const 2).add
    ((intervalIntegrable_lg r (-v) 0 R).div_const 2)) (intervalIntegrable_lg 0 0 0 R),
    intervalIntegral.integral_add ((intervalIntegrable_lg r v 0 R).div_const 2)
    ((intervalIntegrable_lg r (-v) 0 R).div_const 2), intervalIntegral.integral_div,
    intervalIntegral.integral_div, e0]

/-- **(5.11), eq:logprim** (10_axisroots.tex:108-116): for ζ = v + ir with r > 0 and R > 0,
R F(R) - ∫_0^R F(u) du = ½ Re(ζ log((R-ζ)/(R+ζ))) - (π/2) Im ζ, with the principal logarithm. -/
theorem prim_eq {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (v : ℝ) :
    R * pairF r v R - ∫ u in (0:ℝ)..R, pairF r v u =
      (zt r v * Complex.log (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v))).re / 2 - π/2 * (zt r v).im := by
  have e2 : lg r (-v) 0 = lg r v 0 := by unfold lg; congr 2; ring
  have e3 : (Complex.log (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v))).re = lg r v R - lg r (-v) R := by
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 (sub_zt_ne hr v R)) (norm_ne_zero_iff.2 (add_zt_ne hr v R)),
      log_norm_sub, log_norm_add]
  rw [Complex.mul_re, e3, Complex.log_im, ratio_arg hr hR v, zt_re, zt_im, integral_pairF, integral_lg hr.ne',
    integral_lg hr.ne', e2, neg_div, Real.arctan_neg]
  unfold pairF
  rw [lg_zero, sub_neg_eq_add]
  ring

/-- (5.11) for real ζ = v, the case r = 0: R F(R) - ∫_0^R F = (v/2) log|(R-v)/(R+v)|. -/
theorem prim_eq_real {v R : ℝ} (h1 : R ≠ v) (h2 : R ≠ -v) :
    R * pairF 0 v R - ∫ u in (0:ℝ)..R, pairF 0 v u = v / 2 * Real.log |(R - v) / (R + v)| := by
  have e : ∀ c u : ℝ, lg 0 c u = Real.log (u - c) := fun c u => by
    unfold lg
    rw [zero_pow two_ne_zero, zero_add, Real.log_pow]; push_cast; ring
  have h : ∀ c : ℝ, ∫ u in (0:ℝ)..R, lg 0 c u = (R - c) * Real.log (R - c) + c * Real.log c - R := fun c => by
    simp only [e]
    rw [intervalIntegral.integral_comp_sub_right (fun u => Real.log u) c, integral_log, zero_sub, Real.log_neg_eq_log]
    ring
  rw [integral_pairF, h, h, Real.log_abs, Real.log_div (sub_ne_zero.2 h1) (by rw [← sub_neg_eq_add]; exact sub_ne_zero.2 h2)]
  unfold pairF
  rw [e, e, lg_zero, Real.log_neg_eq_log, sub_neg_eq_add]
  ring

/-- "Take real ζ by a limit": the right side of (5.11) tends to (v/2) log|(R-v)/(R+v)| for Im ζ → 0⁺. -/
theorem prim_limit {v R : ℝ} (hR : 0 < R) (h1 : R ≠ v) (h2 : R ≠ -v) :
    Tendsto (fun r : ℝ => (zt r v * Complex.log (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v))).re / 2 - π/2 * (zt r v).im) (𝓝[>] 0)
      (𝓝 (v / 2 * Real.log |(R - v) / (R + v)|)) := by
  have e : ∀ r : ℝ, 0 < r → (zt r v * Complex.log (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v))).re / 2 - π/2 * (zt r v).im =
      v * (lg r v R - lg r (-v) R) / 2 - r * ((Real.arctan ((R - v) / r) + Real.arctan ((R + v) / r)) / 2) := fun r hr => by
    have e3 : (Complex.log (((R:ℂ) - zt r v) / ((R:ℂ) + zt r v))).re = lg r v R - lg r (-v) R := by
      rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 (sub_zt_ne hr v R)) (norm_ne_zero_iff.2 (add_zt_ne hr v R)),
        log_norm_sub, log_norm_add]
    rw [Complex.mul_re, e3, Complex.log_im, ratio_arg hr hR v, zt_re, zt_im]
    ring
  have c1 : ∀ c : ℝ, R ≠ c → Tendsto (fun r : ℝ => lg r c R) (𝓝[>] 0) (𝓝 (Real.log (R - c))) := fun c hc => by
    have h3 : Tendsto (fun r : ℝ => lg r c R) (𝓝 0) (𝓝 (lg 0 c R)) := by
      unfold lg
      have h4 : (0:ℝ) ^ 2 + (R - c) ^ 2 ≠ 0 := by
        have := sub_ne_zero.2 hc
        positivity
      exact (ContinuousAt.log (f := fun r : ℝ => r ^ 2 + (R - c) ^ 2) (by fun_prop) h4).div_const 2
    have h5 : lg 0 c R = Real.log (R - c) := by
      unfold lg
      rw [zero_pow two_ne_zero, zero_add, Real.log_pow]; push_cast; ring
    rw [h5] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun r : ℝ => r * ((Real.arctan ((R - v) / r) + Real.arctan ((R + v) / r)) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h6 : Tendsto (fun r : ℝ => r * (π/2)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => r * (π/2)) (𝓝 0) (𝓝 (0 * (π/2))) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h6
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    rw [abs_le]
    constructor <;> linarith [Real.arctan_lt_pi_div_two ((R - v) / r), Real.arctan_lt_pi_div_two ((R + v) / r),
      Real.neg_pi_div_two_lt_arctan ((R - v) / r), Real.neg_pi_div_two_lt_arctan ((R + v) / r)]
  have h7 := (((c1 v h1).sub (c1 (-v) h2)).const_mul v |>.div_const 2).sub c2
  have h8 : v * (Real.log (R - v) - Real.log (R - -v)) / 2 - 0 = v / 2 * Real.log |(R - v) / (R + v)| := by
    rw [Real.log_abs, Real.log_div (sub_ne_zero.2 h1) (by rw [← sub_neg_eq_add]; exact sub_ne_zero.2 h2), sub_neg_eq_add]
    ring
  rw [h8] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (e r hr).symm

/-- The value of (5.11) is not positive for v ≥ 0, r ≥ 0, R > 0; at r = 0 the point R = v is left out, where F has a logarithmic
singularity. -/
theorem prim_le {r v R : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hR : 0 < R) (h : r = 0 → R ≠ v) :
    R * pairF r v R - ∫ u in (0:ℝ)..R, pairF r v u ≤ 0 := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [prim_eq_real (h rfl) (by linarith)]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    refine Real.log_nonpos (abs_nonneg _) ?_
    rw [abs_div, div_le_one (abs_pos.2 (by linarith)), abs_of_pos (show 0 < R + v by linarith)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact prim_nonpos hr.ne' v hR

/-- "Infinity contributes F = -log u and gives -R." -/
theorem prim_infty (R : ℝ) : R * (-Real.log R) - ∫ u in (0:ℝ)..R, -Real.log u = -R := by
  rw [intervalIntegral.integral_neg, integral_log]; ring

#print axioms pairF_deriv
#print axioms ratio_arg_mem
#print axioms ratio_arg_zero
#print axioms prim_eq
#print axioms prim_eq_real
#print axioms prim_infty
end XXZ.AnnalsGibbs.TBA.LogQuad
end
