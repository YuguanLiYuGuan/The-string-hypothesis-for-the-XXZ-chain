import AnnalsGibbs.ClaudeTBAPotL
import AnnalsGibbs.ClaudeTBABareE

/-!
(5.2) of 09_segments.tex for Δ > 1.  The cylinder ℂ/2πℤ with its two ends is identified with the sphere by e^{iw}; the
end +i∞ goes to 0 and -i∞ to ∞.  In this coordinate the kernel 𝓛 differs from the kernel on the plane by u/2 and by a
continuous function of the source, so that weak convergence implies convergence of the potentials in L¹ on bounded sets.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad
open Axis

instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- e^{iw} for w = x + iu. -/
def zC (x : Circ) (u : ℝ) : ℂ := (Real.exp (-u) : ℂ) * (AddCircle.toCircle x : ℂ)

theorem zC_norm (x : Circ) (u : ℝ) : ‖zC x u‖ = Real.exp (-u) := by
  unfold zC
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem zC_ne (x : Circ) (u : ℝ) : zC x u ≠ 0 := by
  rw [← norm_pos_iff, zC_norm]; exact Real.exp_pos _

theorem zC_coe (x u : ℝ) : zC (x : Circ) u = ((Real.exp (-u) * Real.cos x : ℝ) : ℂ) + ((Real.exp (-u) * Real.sin x : ℝ) : ℂ) * Complex.I := by
  unfold zC
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have e : 2 * π / (2 * π) * x = x := by field_simp
  rw [e, Complex.exp_mul_I]
  push_cast; ring

theorem zC_cont : Continuous fun q : Circ × ℝ => zC q.1 q.2 := by
  unfold zC
  have h1 : Continuous fun q : Circ × ℝ => (AddCircle.toCircle q.1 : ℂ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd.neg)).mul h1

/-- |e^{iw} - e^{iw'}|² = 2 e^{-u-v} (cosh(u-v) - cos(x-x')). -/
theorem zC_dist (x x' u v : ℝ) : ‖zC (x : Circ) u - zC (x' : Circ) v‖^2 =
    2 * Real.exp (-u-v) * (Real.cosh (u-v) - Real.cos (x-x')) := by
  rw [zC_coe, zC_coe, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [Real.cos_sub, Real.cosh_eq]
  have e1 : Real.exp (-u-v) * Real.exp (u-v) = Real.exp (-v) ^ 2 := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-u-v) * Real.exp (-(u-v)) = Real.exp (-u) ^ 2 := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (-u-v) = Real.exp (-u) * Real.exp (-v) := by rw [← Real.exp_add]; congr 1
  have s1 := Real.sin_sq_add_cos_sq x
  have s2 := Real.sin_sq_add_cos_sq x'
  have r : 2 * Real.exp (-u-v) * ((Real.exp (u-v) + Real.exp (-(u-v)))/2 - (Real.cos x * Real.cos x' + Real.sin x * Real.sin x')) =
      Real.exp (-v)^2 + Real.exp (-u)^2 - 2 * (Real.exp (-u) * Real.exp (-v)) * (Real.cos x * Real.cos x' + Real.sin x * Real.sin x') := by
    rw [← e1, ← e2, ← e3]; ring
  rw [r]
  linear_combination (Real.exp (-u))^2 * s1 + (Real.exp (-v))^2 * s2

/-- The distance is at least e^{-u} |sin((x-x')/2)|. -/
theorem zC_far (x x' u v : ℝ) : Real.exp (-u) * |Real.sin ((x-x')/2)| ≤ ‖zC (x : Circ) u - zC (x' : Circ) v‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [mul_pow, sq_abs]
  have e : ‖zC (x : Circ) u - zC (x' : Circ) v‖^2 = Real.exp (-u)^2 + Real.exp (-v)^2 -
      2 * (Real.exp (-u) * Real.exp (-v)) * (1 - 2 * Real.sin ((x-x')/2)^2) := by
    rw [zC_dist, Real.cosh_eq]
    have e1 : Real.exp (-u-v) * Real.exp (u-v) = Real.exp (-v) ^ 2 := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-u-v) * Real.exp (-(u-v)) = Real.exp (-u) ^ 2 := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (-u-v) = Real.exp (-u) * Real.exp (-v) := by rw [← Real.exp_add]; congr 1
    have e4 : Real.cos (x-x') = 1 - 2 * Real.sin ((x-x')/2)^2 := by
      have h1 := Real.cos_two_mul ((x-x')/2)
      have h2 := Real.sin_sq_add_cos_sq ((x-x')/2)
      rw [show 2 * ((x-x')/2) = x - x' by ring] at h1
      rw [h1]; linarith
    rw [e4, ← e1, ← e2, ← e3]; ring
  rw [e]
  set r := Real.exp (-u)
  set p := Real.exp (-v)
  have hr : 0 < r := Real.exp_pos _
  have hp : 0 < p := Real.exp_pos _
  set s := Real.sin ((x-x')/2)^2 with hs
  have s0 : 0 ≤ s := sq_nonneg _
  have s1 : s ≤ 1 := Real.sin_sq_le_one _
  have hrp : 0 < r * p := mul_pos hr hp
  rcases le_total (1 - 2*s) 0 with h | h
  · nlinarith [mul_nonneg hrp.le (neg_nonneg.2 h), sq_nonneg r, sq_nonneg p]
  · nlinarith [sq_nonneg (p - r * (1 - 2*s)), mul_nonneg (sq_nonneg r) s0, mul_nonneg (mul_nonneg (sq_nonneg r) s0) h]

/-- The coordinate e^{iw} on the cylinder with its two ends. -/
def zeta : Cyl → OnePoint ℂ
  | .inl p => (zC p.1 p.2 : OnePoint ℂ)
  | .inr true => ((0:ℂ) : OnePoint ℂ)
  | .inr false => OnePoint.infty

theorem zeta_meas : Measurable zeta := by
  have h1 : Measurable fun p : Circ × ℝ => ((zC p.1 p.2 : ℂ) : OnePoint ℂ) := (OnePoint.continuous_coe.comp zC_cont).measurable
  have h2 : zeta = Sum.elim (fun p : Circ × ℝ => ((zC p.1 p.2 : ℂ) : OnePoint ℂ)) (fun b : Bool => zeta (.inr b)) := by
    ext c
    rcases c with p | b
    · rfl
    · rfl
  rw [h2]
  exact measurable_fun_sum h1 Measurable.of_discrete

/-- log((1+|ζ|)/max(1,|ζ|)), zero at infinity. -/
def tauS (p : OnePoint ℂ) : ℝ := p.elim 0 fun w => Real.log ((1 + ‖w‖) / max 1 ‖w‖)

theorem tauS_cont : Continuous tauS := by
  unfold tauS
  rw [OnePoint.continuous_iff]
  constructor
  · simp only [OnePoint.elim_infty, OnePoint.elim_some]
    rw [coclosedCompact_eq_cocompact]
    have hi : Tendsto (fun w : ℂ => ‖w‖⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
    have h1 : Tendsto (fun w : ℂ => Real.log (‖w‖⁻¹ + 1)) (cocompact ℂ) (𝓝 0) := by
      have h2 : Tendsto (fun w : ℂ => ‖w‖⁻¹ + 1) (cocompact ℂ) (𝓝 1) := by simpa using hi.add_const 1
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
      rwa [Real.log_one] at this
    refine h1.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with w hw
    have h3 : ‖w‖ ≠ 0 := by intro h; rw [h] at hw; linarith
    rw [max_eq_right hw]
    congr 1
    field_simp
  · simp only [OnePoint.elim_some]
    have h1 : ∀ w : ℂ, 0 < max 1 ‖w‖ := fun w => lt_max_of_lt_left one_pos
    exact ((by fun_prop : Continuous fun w : ℂ => 1 + ‖w‖).div (by fun_prop : Continuous fun w : ℂ => max 1 ‖w‖) fun w => (h1 w).ne').log
      fun w => (div_pos (by positivity) (h1 w)).ne'

theorem tauS_abs (p : OnePoint ℂ) : |tauS p| ≤ Real.log 2 := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction p using OnePoint.rec with
  | infty => simpa [tauS] using h2
  | coe w =>
    simp only [tauS, OnePoint.elim_some]
    have h0 := norm_nonneg w
    have h1 : 0 < max 1 ‖w‖ := lt_max_of_lt_left one_pos
    have h3 : 1 ≤ (1 + ‖w‖) / max 1 ‖w‖ := by
      rw [le_div_iff₀ h1, one_mul]; exact max_le (by linarith) (by linarith)
    have h4 : (1 + ‖w‖) / max 1 ‖w‖ ≤ 2 := by
      rw [div_le_iff₀ h1]
      have a1 := le_max_left 1 ‖w‖
      have a2 := le_max_right 1 ‖w‖
      linarith
    rw [abs_of_nonneg (Real.log_nonneg h3)]
    exact Real.log_le_log (by linarith) h4

/-- The kernel in the coordinate e^{iw}. -/
def kC0 (q : Circ × ℝ) (c : Cyl) : ℝ := (zeta c).elim 0 (LogQuad.ker (zC q.1 q.2)) + q.2 / 2 + tauS (zeta c)
def kCr (n : ℕ) (q : Circ × ℝ) (c : Cyl) : ℝ := (zeta c).elim 0 (kerR (eps n) (zC q.1 q.2)) + q.2 / 2 + tauS (zeta c)

theorem cosh_sub_cos_pos {a b u v : ℝ} (h : ¬ ((a : Circ) = (b : Circ) ∧ u = v)) : 0 < Real.cosh (u-v) - Real.cos (a-b) := by
  have h1 := Real.one_le_cosh (u-v)
  have h2 := Real.cos_le_one (a-b)
  rcases h1.eq_or_lt with h3 | h3
  · rcases h2.eq_or_lt with h4 | h4
    · exfalso
      refine h ⟨?_, ?_⟩
      · obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h4
        have h5 : ((a - b : ℝ) : Circ) = 0 := (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨n, by rw [zsmul_eq_mul]; exact hn⟩
        rw [AddCircle.coe_sub] at h5
        exact sub_eq_zero.1 h5
      · have h5 : u - v = 0 := by
          by_contra h6
          exact absurd h3.symm (Real.one_lt_cosh.2 h6).ne'
        linarith
    · linarith
  · linarith

/-- 𝓛(w,w') = log|φ(w-w')| - |Im w'|/2 + log 2 away from w = w'. -/
theorem kerCyl_eq {q : Circ × ℝ} {c : Cyl} (h : c ≠ .inl q) : kerCyl q.1 q.2 c = kC0 q c := by
  obtain ⟨x, u⟩ := q
  rcases c with ⟨x', v⟩ | b
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x'
    change kerCyl (a : Circ) u (.inl ((b : Circ), v)) = kC0 ((a : Circ), u) (.inl ((b : Circ), v))
    have hp : 0 < Real.cosh (u-v) - Real.cos (a-b) := cosh_sub_cos_pos fun h' => h (by rw [h'.1, h'.2])
    have h1 : 0 < ‖zC (a : Circ) u - zC (b : Circ) v‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      have := zC_dist a b u v
      rw [← h0] at this
      have h2 : 0 < 2 * Real.exp (-u-v) * (Real.cosh (u-v) - Real.cos (a-b)) := by positivity
      rw [← this] at h2
      norm_num at h2
    have h2 : Real.log ‖zC (a : Circ) u - zC (b : Circ) v‖ = (Real.log 2 + (-u-v) + Real.log (Real.cosh (u-v) - Real.cos (a-b))) / 2 := by
      have h3 := congrArg Real.log (zC_dist a b u v)
      rw [Real.log_pow, Real.log_mul (by positivity) hp.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h3
      push_cast at h3
      linarith
    have h4 : Real.log (max 1 (Real.exp (-v))) = (|v| - v) / 2 := by
      rcases le_total 0 v with hv | hv
      · rw [max_eq_left (by rw [Real.exp_le_one_iff]; linarith), Real.log_one, abs_of_nonneg hv]; ring
      · rw [max_eq_right (by rw [Real.one_le_exp_iff]; linarith), Real.log_exp, abs_of_nonpos hv]; ring
    have h5 : kerCyl (a : Circ) u (.inl ((b : Circ), v)) = UCirc ((a - b : ℝ) : Circ) (u - v) - (|v| / 2 - Real.log 2) := rfl
    have h6 : kC0 ((a : Circ), u) (.inl ((b : Circ), v)) = LogQuad.ker (zC (a : Circ) u) (zC (b : Circ) v) + u / 2 +
        Real.log ((1 + ‖zC (b : Circ) v‖) / max 1 ‖zC (b : Circ) v‖) := rfl
    have h7 : 0 < 1 + Real.exp (-v) := by positivity
    have h8 : 0 < max 1 (Real.exp (-v)) := lt_max_of_lt_left one_pos
    rw [h5, h6, UCirc_coe, USin_eq, zC_norm, Real.log_div h7.ne' h8.ne', h4, Real.log_div hp.ne' two_ne_zero]
    unfold LogQuad.ker
    rw [norm_div, zC_norm, Real.log_div h1.ne' (by simp), Real.log_div h7.ne' two_ne_zero, h2, Complex.norm_ofNat]
    ring
  · cases b with
    | true =>
      change -u / 2 = LogQuad.ker (zC x u) 0 + u / 2 + Real.log ((1 + ‖(0:ℂ)‖) / max 1 ‖(0:ℂ)‖)
      unfold LogQuad.ker
      rw [sub_zero, norm_div, zC_norm, norm_zero, add_zero, Complex.norm_ofNat, Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp,
        max_eq_left zero_le_one, div_one, Real.log_one, one_div, Real.log_inv]
      ring
    | false =>
      change u / 2 = 0 + u / 2 + 0
      ring

/-! ### Convergence -/

/-- The part |Im w| ≤ R of the cylinder. -/
def boxC (R : ℝ) : Measure (Circ × ℝ) := volume.prod (volume.restrict (Icc (-R) R))

instance (R : ℝ) : IsFiniteMeasure (boxC R) := by unfold boxC; infer_instance

theorem kC_meas {f : ℂ → ℂ → ℝ} (hf : Measurable fun p : ℂ × ℂ => f p.1 p.2) :
    Measurable fun s : (Circ × ℝ) × Cyl => (zeta s.2).elim 0 (f (zC s.1.1 s.1.2)) + s.1.2 / 2 + tauS (zeta s.2) := by
  have h1 : Measurable fun s : (Circ × ℝ) × OnePoint ℂ => s.2.elim (0:ℝ) (f (zC s.1.1 s.1.2)) :=
    meas_elim₀ (f := fun q : Circ × ℝ => f (zC q.1 q.2))
      (comp2 (f := f) hf (a := fun s : (Circ × ℝ) × ℂ => zC s.1.1 s.1.2) (b := fun s : (Circ × ℝ) × ℂ => s.2)
        (zC_cont.measurable.comp measurable_fst) measurable_snd)
  have h2 : Measurable fun s : (Circ × ℝ) × Cyl => (s.1, zeta s.2) := measurable_fst.prodMk (zeta_meas.comp measurable_snd)
  exact ((h1.comp h2).add ((measurable_snd.comp measurable_fst).div_const 2)).add
    (tauS_cont.measurable.comp (zeta_meas.comp measurable_snd))

theorem boxC_mem (R : ℝ) : ∀ᵐ q ∂(boxC R), q.2 ∈ Icc (-R) R := by
  have h1 : boxC R = (volume.prod volume).restrict (univ ×ˢ Icc (-R) R) := by
    unfold boxC
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h1]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with q hq using hq.2

theorem kCr_bound (R : ℝ) (n : ℕ) : ∀ᵐ q ∂(boxC R), ∀ c, |kCr n q c| ≤
    |Real.log ((1 + Real.exp R)/eps n + 1)| + |R| / 2 + Real.log 2 := by
  filter_upwards [boxC_mem R] with q hq c
  have h1 : ∀ p : OnePoint ℂ, |p.elim (0:ℝ) (kerR (eps n) (zC q.1 q.2))| ≤ |Real.log ((1 + Real.exp R)/eps n + 1)| := by
    intro p
    induction p using OnePoint.rec with
    | infty => simp
    | coe w =>
      refine (kerR_bound (eps_pos n) (eps_le n) ?_ w).trans (le_abs_self _)
      rw [zC_norm]
      exact Real.exp_le_exp.2 (by linarith [hq.1])
  have h2 : |q.2 / 2| ≤ |R| / 2 := by
    rw [abs_div, abs_two]
    have : |q.2| ≤ |R| := (abs_le.2 hq).trans (le_abs_self R)
    linarith
  unfold kCr
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h1 _) h2)) (tauS_abs _))

/-- ‖y‖^{-1/2} on the circle. -/
def sqC (y : Circ) : ℝ≥0∞ := ENNReal.ofReal (‖y‖ ^ (-(1/2) : ℝ))

theorem meas_sqC : Measurable sqC := by
  unfold sqC
  exact (measurable_norm.pow_const _).ennreal_ofReal

theorem lintegral_sqC : ∫⁻ y, sqC y ≠ ⊤ := by
  rw [← AddCircle.lintegral_preimage (2*π) (-π) sqC]
  have h1 : ∫⁻ x in Ioc (-π) (-π + 2*π), sqC (x : Circ) ≤ ∫⁻ x in Ioc (-π) (-π + 2*π), (sqi x + 1) := by
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    have hx' : |x| ≤ |2 * π| / 2 := by
      rw [abs_of_pos Real.two_pi_pos, abs_le]; constructor <;> linarith [hx.1, hx.2]
    unfold sqC sqi
    rw [(AddCircle.norm_coe_eq_abs_iff (2*π) Real.two_pi_pos.ne').2 hx']
    by_cases h : |x| ≤ 1
    · simp only [h, ite_true]; exact le_self_add
    · simp only [h, ite_false, ENNReal.ofReal_zero, zero_add]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (not_le.1 h).le (by norm_num))
  refine (h1.trans_lt ?_).ne
  rw [lintegral_add_left meas_sqi, setLIntegral_one, Real.volume_Ioc]
  exact ENNReal.add_lt_top.2 ⟨(setLIntegral_le_lintegral _ _).trans_lt lintegral_sqi.lt_top, ENNReal.ofReal_lt_top⟩

def etaC (R : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2 * √(eps n * (π * Real.exp R))) * (∫⁻ y, sqC y) * ENNReal.ofReal (2*R)

theorem etaC_ne (R : ℝ) (n : ℕ) : etaC R n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top lintegral_sqC) ENNReal.ofReal_ne_top

theorem etaC_lim (R : ℝ) : Tendsto (etaC R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (2 * √(eps n * (π * Real.exp R)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => 2 * √(eps n * (π * Real.exp R))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => eps n * (π * Real.exp R)) atTop (𝓝 0) := by simpa using eps_lim.mul_const (π * Real.exp R)
      have := ((Real.continuous_sqrt.tendsto 0).comp h3).const_mul 2
      simpa using this
    simpa using ENNReal.tendsto_ofReal h2
  have h3 := ENNReal.Tendsto.mul_const (b := ∫⁻ y, sqC y) h1 (Or.inr lintegral_sqC)
  have h4 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (2*R)) h3 (Or.inr ENNReal.ofReal_ne_top)
  simp only [zero_mul] at h4
  exact h4

/-- The distance on the circle controls the distance of the points e^{iw}. -/
theorem zC_far' (x x' : Circ) (u v : ℝ) : Real.exp (-u) * (‖x - x'‖ / π) ≤ ‖zC x u - zC x' v‖ := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x'
  obtain ⟨d, hd, h1, h2⟩ := Raw.circ_rep (x - (b : Circ))
  have h3 : x = ((d + b : ℝ) : Circ) := by rw [AddCircle.coe_add, hd]; abel
  change Real.exp (-u) * (‖x - (b : Circ)‖ / π) ≤ ‖zC x u - zC (b : Circ) v‖
  rw [← h1]
  refine le_trans (mul_le_mul_of_nonneg_left (Raw.abs_sin_ge h2) (Real.exp_pos _).le) ?_
  have h4 := zC_far (d + b) b u v
  rw [add_sub_cancel_right] at h4
  rw [h3]; exact h4

theorem zC_far0 (x : Circ) (u : ℝ) : Real.exp (-u) * (‖x - 0‖ / π) ≤ ‖zC x u - 0‖ := by
  obtain ⟨d, hd, h1, h2⟩ := Raw.circ_rep (x - 0)
  rw [← h1, sub_zero, zC_norm]
  have : |d| / π ≤ 1 := by rw [div_le_one Real.pi_pos]; exact h2
  nlinarith [Real.exp_pos (-u)]

theorem kC_err1 {R : ℝ} {n : ℕ} {x x' : Circ} {u : ℝ} (hu : u ∈ Icc (-R) R) (hx : x ≠ x') {w : ℂ}
    (hw : Real.exp (-u) * (‖x - x'‖ / π) ≤ ‖zC x u - w‖) :
    ENNReal.ofReal |LogQuad.ker (zC x u) w - kerR (eps n) (zC x u) w| ≤
      ENNReal.ofReal (2 * √(eps n * (π * Real.exp R))) * sqC (x - x') := by
  have h0 : 0 < ‖x - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hs : 0 < Real.exp (-R) * (‖x - x'‖ / π) := by positivity
  have h1 : Real.exp (-R) * (‖x - x'‖ / π) ≤ ‖zC x u - w‖ := by
    refine le_trans ?_ hw
    gcongr
    exact hu.2
  have h2 : 0 < 1 + ‖w‖ := by positivity
  have h3 : LogQuad.ker (zC x u) w = Real.log (‖zC x u - w‖ / (1 + ‖w‖)) := by
    unfold LogQuad.ker
    rw [← Real.log_div (norm_ne_zero_iff.2 (div_ne_zero (norm_pos_iff.1 (hs.trans_le h1)) two_ne_zero)) (by positivity), norm_div]
    congr 1
    simp only [Complex.norm_ofNat]
    field_simp
  have h4 := log_reg_err (eps_pos n).le hs h1 h2
  rw [h3]
  unfold kerR sqC
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h4.trans (le_of_eq ?_))
  have e : eps n / (Real.exp (-R) * (‖x - x'‖ / π)) = eps n * (π * Real.exp R) / ‖x - x'‖ := by
    rw [Real.exp_neg]; field_simp
  rw [e, Real.sqrt_div (by have := eps_pos n; positivity), Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow]
  ring

theorem kC_err (R : ℝ) (n : ℕ) (c : Cyl) : ∫⁻ q, ENNReal.ofReal |kC0 q c - kCr n q c| ∂(boxC R) ≤ etaC R n := by
  have key : ∀ x' : Circ, (∀ q : Circ × ℝ, q.2 ∈ Icc (-R) R → q.1 ≠ x' → ENNReal.ofReal |kC0 q c - kCr n q c| ≤
      ENNReal.ofReal (2 * √(eps n * (π * Real.exp R))) * sqC (q.1 - x')) →
      ∫⁻ q, ENNReal.ofReal |kC0 q c - kCr n q c| ∂(boxC R) ≤ etaC R n := by
    intro x' h1
    have hm : Measurable fun q : Circ × ℝ => ENNReal.ofReal |kC0 q c - kCr n q c| := by
      have m1 := (kC_meas LogQuad.measurable_ker).comp (measurable_id.prodMk (measurable_const (a := c)) : Measurable fun q : Circ × ℝ => (q, c))
      have m2 := (kC_meas (kerR_meas (eps n))).comp (measurable_id.prodMk (measurable_const (a := c)) : Measurable fun q : Circ × ℝ => (q, c))
      exact (continuous_abs.measurable.comp (m1.sub m2)).ennreal_ofReal
    unfold boxC
    rw [lintegral_prod_symm' _ hm]
    calc ∫⁻ u in Icc (-R) R, ∫⁻ x : Circ, ENNReal.ofReal |kC0 (x, u) c - kCr n (x, u) c|
        ≤ ∫⁻ _ in Icc (-R) R, ENNReal.ofReal (2 * √(eps n * (π * Real.exp R))) * (∫⁻ y, sqC y) := by
          refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
          have h2 : ∀ᵐ x : Circ, x ≠ x' := by
            have h3 := Raw.ae_norm_pos
            have h4 := (measurePreserving_sub_right volume x').quasiMeasurePreserving.ae h3
            filter_upwards [h4] with x hx
            exact sub_ne_zero.1 (norm_pos_iff.1 hx)
          calc ∫⁻ x : Circ, ENNReal.ofReal |kC0 (x, u) c - kCr n (x, u) c|
              ≤ ∫⁻ x : Circ, ENNReal.ofReal (2 * √(eps n * (π * Real.exp R))) * sqC (x - x') := by
                refine lintegral_mono_ae ?_
                filter_upwards [h2] with x hx using h1 (x, u) hu hx
            _ = _ := by
                have hm' : Measurable fun x : Circ => sqC (x - x') := meas_sqC.comp (measurable_id.sub_const x')
                rw [lintegral_const_mul _ hm', lintegral_sub_right_eq_self sqC x']
      _ = etaC R n := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
          unfold etaC
          congr 2; ring
  have e : ∀ q : Circ × ℝ, kC0 q c - kCr n q c = (zeta c).elim 0 (LogQuad.ker (zC q.1 q.2)) - (zeta c).elim 0 (kerR (eps n) (zC q.1 q.2)) := by
    intro q; unfold kC0 kCr; ring
  rcases c with ⟨x', v⟩ | b
  · refine key x' fun q hq hx => ?_
    rw [e]
    exact kC_err1 hq hx (zC_far' q.1 x' q.2 v)
  · cases b with
    | true =>
      refine key 0 fun q hq hx => ?_
      rw [e]
      exact kC_err1 hq hx (zC_far0 q.1 q.2)
    | false =>
      refine key 0 fun q hq hx => ?_
      rw [e]
      change ENNReal.ofReal |(0:ℝ) - 0| ≤ _
      simp

/-- The measure on the sphere in the coordinate e^{iw}. -/
def sph (μ : Measure Cyl) [IsFiniteMeasure μ] : FiniteMeasure (OnePoint ℂ) := ⟨μ.map zeta, inferInstance⟩

theorem sph_univ (μ : Measure Cyl) [IsFiniteMeasure μ] : (sph μ : Measure (OnePoint ℂ)) univ = μ univ := by
  change (μ.map zeta) univ = _
  rw [Measure.map_apply zeta_meas MeasurableSet.univ, preimage_univ]

/-- The potential with the kernel in the coordinate e^{iw}, almost everywhere. -/
theorem VC_ae (μ : Measure Cyl) [IsFiniteMeasure μ] (R : ℝ) : ∀ᵐ q ∂(boxC R), VC μ q.1 q.2 = ∫ c, kC0 q c ∂μ := by
  have hs : MeasurableSet {s : (Circ × ℝ) × Cyl | s.2 ≠ Sum.inl s.1} := by
    let g : Cyl → (Circ × ℝ) × Bool := Sum.elim (fun p => (p, true)) (fun _ => (0, false))
    have hg : Measurable g := measurable_fun_sum (measurable_id.prodMk measurable_const) measurable_const
    have h1 : MeasurableSet {s : (Circ × ℝ) × Cyl | g s.2 = (s.1, true)} :=
      measurableSet_eq_fun (hg.comp measurable_snd) (measurable_fst.prodMk measurable_const)
    convert h1.compl using 1
    ext ⟨q, c⟩
    rcases c with p | b
    · simp [g, Sum.inl_injective.eq_iff]
    · simp [g]
  have h1 : ∀ᵐ q ∂(boxC R), ∀ᵐ c ∂μ, c ≠ Sum.inl q := by
    refine (Measure.ae_ae_comm hs).2 (ae_of_all _ fun c => ?_)
    rcases c with p | b
    · have h2 : ∀ᵐ q ∂(boxC R), q ≠ p := by
        have h3 := Raw.ae_norm_pos
        have h4 := (measurePreserving_sub_right volume p.1).quasiMeasurePreserving.ae h3
        have h5 : ∀ᵐ q ∂(boxC R), 0 < ‖q.1 - p.1‖ := Measure.quasiMeasurePreserving_fst.ae h4
        filter_upwards [h5] with q hq h
        rw [h, sub_self, norm_zero] at hq
        exact lt_irrefl _ hq
      filter_upwards [h2] with q hq h
      exact hq (Sum.inl_injective h).symm
    · exact ae_of_all _ fun q h => by cases h
  filter_upwards [h1] with q hq
  exact integral_congr_ae (hq.mono fun c hc => kerCyl_eq hc)

/-- **(5.2) for Δ > 1.**  Weak convergence on the cylinder with its two ends, that is on the sphere in the coordinate
e^{iw}, implies convergence of the potentials in L¹ on bounded sets. -/
theorem pot_circ {m : ℕ → Measure Cyl} [∀ L, IsFiniteMeasure (m L)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun L => sph (m L)) atTop (𝓝 (sph m₀))) (R : ℝ) :
    Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |VC (m L) q.1 q.2 - VC m₀ q.1 q.2| ∂(boxC R)) atTop (𝓝 0) := by
  have hmass : Tendsto (fun L => (sph (m L)).mass) atTop (𝓝 (sph m₀).mass) := h.mass
  obtain ⟨C, hC⟩ := hmass.bddAbove_range
  have h1 : ∀ L, m L univ ≤ ((C ⊔ (sph m₀).mass : NNReal) : ℝ≥0∞) := fun L => by
    rw [← sph_univ, ← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 ((hC (mem_range_self L)).trans le_sup_left)
  have h2 : m₀ univ ≤ ((C ⊔ (sph m₀).mass : NNReal) : ℝ≥0∞) := by
    rw [← sph_univ, ← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 le_sup_right
  have h3 := pot_tendsto (lam := boxC R) (m := m) (m₀ := m₀) (k := kC0) (kr := kCr)
    ENNReal.coe_ne_top h1 h2 (kC_meas LogQuad.measurable_ker) (fun n => kC_meas (kerR_meas (eps n))) (kCr_bound R) (kC_err R) (etaC_ne R) (etaC_lim R) fun n =>
      Eventually.of_forall fun q => ?_
  · refine h3.congr fun L => lintegral_congr_ae ?_
    filter_upwards [VC_ae (m L) R, VC_ae m₀ R] with q h4 h5
    rw [h4, h5]
  · let g : OnePoint ℂ → ℝ := fun p => p.elim 0 (kerR (eps n) (zC q.1 q.2)) + q.2 / 2 + tauS p
    have hg : Continuous g := ((kerR_cont (eps_pos n) (zC q.1 q.2)).add continuous_const).add tauS_cont
    have h4 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h) (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)
    have h5 : ∀ (μ : Measure Cyl) [IsFiniteMeasure μ], ∫ p, g p ∂(μ.map zeta) = ∫ c, kCr n q c ∂μ := fun μ _ =>
      integral_map zeta_meas.aemeasurable hg.aestronglyMeasurable
    have h6 : Tendsto (fun L => ∫ p, g p ∂((m L).map zeta)) atTop (𝓝 (∫ p, g p ∂(m₀.map zeta))) := h4
    rw [h5 m₀] at h6
    exact h6.congr fun L => h5 (m L)

#print axioms kerCyl_eq
#print axioms pot_circ

end XXZ.AnnalsGibbs.TBA.Lim
