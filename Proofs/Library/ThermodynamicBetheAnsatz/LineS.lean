import AnnalsGibbs.ClaudeTBALineD
import AnnalsGibbs.ClaudeTBAAna

/-!
The function S of a finite measure on Circ × ℝ (13_matching.tex).  The kernel EC(θ) = cosh(q(π-|θ|))/sinh(πq) is Lipschitz and
differentiable away from θ = 0, where its slope jumps by -2q.  Hence S is continuous, and its kink at the phase θ is 2q times the
transform of the restriction of the measure to the line at θ.  For every pair of phases the difference of the potentials
V(θ₁,x) - V(θ₂,x) is integrable in x, and its transform is -(π/q)(S(θ₁) - S(θ₂)).  This follows by integrating the derivative
-πK_{s/π}(x) of log|cosh((x+is)/2)| in s, with a bound of log|1 - e^{-|x|+iθ}| that is integrable in x and does not depend on θ.

The auxiliary lemmas are in the namespace LineS.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim

/-! ### The kernel EC -/

namespace LineS

theorem norm_le_pi (θ : Circ) : ‖θ‖ ≤ π := by
  have h := AddCircle.norm_le_half_period (2*π) (x := θ) (by positivity)
  rwa [abs_of_pos (by positivity), mul_div_cancel_left₀ π two_ne_zero] at h

theorem norm_coe_of {t : ℝ} (h : |t| ≤ π) : ‖(t : Circ)‖ = |t| := by
  refine (AddCircle.norm_coe_eq_abs_iff (2*π) (by positivity)).2 ?_
  rwa [abs_of_pos (by positivity : 0 < 2*π), mul_div_cancel_left₀ π two_ne_zero]

theorem norm_coe_le (t : ℝ) : ‖(t : Circ)‖ ≤ |t| := by
  rcases le_total |t| π with h | h
  · exact (norm_coe_of h).le
  · exact (norm_le_pi _).trans h

theorem cosh_lip (q : ℝ) {a b : ℝ} (ha : |a| ≤ π) (hb : |b| ≤ π) :
    |Real.cosh (q*a) - Real.cosh (q*b)| ≤ |q| * Real.sinh (π*|q|) * |a - b| :=
  (convex_Icc (-π) π).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => Real.cosh (q*t))
    (f' := fun t => Real.sinh (q*t) * q) (C := |q| * Real.sinh (π*|q|)) (x := b) (y := a) (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => q*t) q t := by simpa using (hasDerivAt_id t).const_mul q
      exact h1.cosh.hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm, Real.abs_sinh]
      refine mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.2 ?_) (abs_nonneg q)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ht) (abs_nonneg q)) (abs_le.1 hb) (abs_le.1 ha)

end LineS
open LineS

/-- EC on the fundamental domain [0, 2π]. -/
theorem EC_coe {q t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2*π) : EC q (t : Circ) = Real.cosh (q*(π-t)) / Real.sinh (π*q) := by
  unfold EC
  rcases le_total t π with h | h
  · rw [norm_coe_of (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
  · have h2 := AddCircle.coe_add_period (2*π) (t - 2*π)
    rw [sub_add_cancel] at h2
    rw [h2, norm_coe_of (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith),
      show q * (π - -(t - 2*π)) = -(q * (π - t)) by ring, Real.cosh_neg]

/-- EC at the phase π + s. -/
theorem EC_pi {q s : ℝ} (h : |s| ≤ π) : EC q ((π+s : ℝ) : Circ) = Real.cosh (q*s) / Real.sinh (π*q) := by
  have h1 := abs_le.1 h
  rw [EC_coe (by linarith) (by linarith), show q * (π - (π + s)) = -(q*s) by ring, Real.cosh_neg]

/-- EC is even. -/
theorem EC_neg (q : ℝ) (θ : Circ) : EC q (-θ) = EC q θ := by unfold EC; rw [norm_neg]

/-- EC is continuous on the circle. -/
theorem EC_cont (q : ℝ) : Continuous (EC q) := by unfold EC; fun_prop

/-- EC is Lipschitz with the constant |q|. -/
theorem EC_lip {q : ℝ} (hq : q ≠ 0) (θ θ' : Circ) : |EC q θ - EC q θ'| ≤ |q| * ‖θ - θ'‖ := by
  have hπ := Real.pi_pos
  have a : ∀ θ : Circ, |π - ‖θ‖| ≤ π := fun θ => by
    have h1 := norm_le_pi θ
    have h2 := norm_nonneg θ
    rw [abs_le]; constructor <;> linarith
  have h1 := cosh_lip q (a θ) (a θ')
  have h2 : 0 < Real.sinh (π*|q|) := Real.sinh_pos_iff.2 (by positivity)
  have h3 : |Real.sinh (π*q)| = Real.sinh (π*|q|) := by rw [Real.abs_sinh, abs_mul, abs_of_pos hπ]
  have h4 : |π - ‖θ‖ - (π - ‖θ'‖)| ≤ ‖θ - θ'‖ := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact abs_norm_sub_norm_le θ θ'
  unfold EC
  rw [← sub_div, abs_div, h3, div_le_iff₀ h2]
  calc _ ≤ |q| * Real.sinh (π*|q|) * |π - ‖θ‖ - (π - ‖θ'‖)| := h1
    _ ≤ |q| * Real.sinh (π*|q|) * ‖θ - θ'‖ := by gcongr
    _ = _ := by ring

/-! ### The function S -/

namespace LineS

theorem EC_bdd (q : ℝ) (θ : Circ) : |EC q θ| ≤ Real.cosh (q*π) / |Real.sinh (π*q)| := by
  unfold EC
  rw [abs_div, abs_of_pos (Real.cosh_pos _)]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  rw [Real.cosh_le_cosh, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
  have h1 := norm_le_pi θ
  have h2 := norm_nonneg θ
  rw [abs_of_nonneg (by linarith), abs_of_pos Real.pi_pos]
  linarith

theorem SS_fun_cont (q : ℝ) (θ : Circ) :
    Continuous fun p : Circ × ℝ => (EC q (θ-p.1) : ℂ) * Complex.exp (q*p.2*Complex.I) := by
  have h := EC_cont q
  fun_prop

theorem SS_fun_bdd (q : ℝ) (θ : Circ) (p : Circ × ℝ) :
    ‖(EC q (θ-p.1) : ℂ) * Complex.exp (q*p.2*Complex.I)‖ ≤ Real.cosh (q*π) / |Real.sinh (π*q)| := by
  rw [norm_mul, Plane.norm_osc, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact EC_bdd q _

end LineS

/-- The integral that defines S converges absolutely. -/
theorem SS_int (q : ℝ) (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (θ : Circ) :
    Integrable (fun p : Circ × ℝ => (EC q (θ-p.1) : ℂ) * Complex.exp (q*p.2*Complex.I)) m :=
  (integrable_const (Real.cosh (q*π) / |Real.sinh (π*q)|)).mono' (SS_fun_cont q θ).aestronglyMeasurable
    (Eventually.of_forall fun p => SS_fun_bdd q θ p)

/-- S is continuous on the circle. -/
theorem SS_cont (q : ℝ) (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] : Continuous (SS q m) := by
  have h := EC_cont q
  refine continuous_of_dominated (bound := fun _ => Real.cosh (q*π) / |Real.sinh (π*q)|)
    (fun θ => (SS_fun_cont q θ).aestronglyMeasurable) (fun θ => Eventually.of_forall fun p => SS_fun_bdd q θ p)
    (integrable_const _) (Eventually.of_forall fun p => ?_)
  fun_prop

/-- S is even if the measure is invariant under θ ↦ -θ. -/
theorem SS_neg {m : Measure (Circ × ℝ)} (hm : m.map (fun p : Circ × ℝ => (-p.1, p.2)) = m) (q : ℝ) (θ : Circ) :
    SS q m (-θ) = SS q m θ := by
  have h1 : Measurable (fun p : Circ × ℝ => (-p.1, p.2)) := by fun_prop
  unfold SS
  conv_lhs => rw [← hm]
  rw [integral_map h1.aemeasurable (SS_fun_cont q (-θ)).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [show -θ - (-p.1, p.2).1 = -(θ - p.1) by change -θ - -p.1 = _; abel, EC_neg]

/-! ### The kink of S -/

namespace LineS

/-- Away from the kink the second difference of EC is of smaller order than b. -/
theorem EC_diff2 (q : ℝ) {φ : Circ} (hφ : φ ≠ 0) :
    Tendsto (fun b : ℝ => (2 * EC q φ - EC q (φ - (b:Circ)) - EC q (φ + (b:Circ))) / b) (𝓝[>] 0) (𝓝 0) := by
  have hπ := Real.pi_pos
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo 0 (2*π), ((t:ℝ) : Circ) = φ := by
    have h1 : ((AddCircle.equivIoc (2*π) 0 φ : ℝ) : Circ) = φ := AddCircle.coe_equivIoc
    have h2 := (AddCircle.equivIoc (2*π) 0 φ).2
    refine ⟨_, ⟨h2.1, lt_of_le_of_ne (h2.2.trans_eq (zero_add _)) fun h3 => hφ ?_⟩, h1⟩
    rw [← h1, h3]
    exact AddCircle.coe_period _
  set g : ℝ → ℝ := fun t => Real.cosh (q*(π-t)) / Real.sinh (π*q) with hg
  have hd : DifferentiableAt ℝ g t := by rw [hg]; fun_prop
  have h1 : HasDerivAt (fun b : ℝ => g (t - b)) (-deriv g t) 0 :=
    HasDerivAt.comp_const_sub t 0 (by rw [sub_zero]; exact hd.hasDerivAt)
  have h2 : HasDerivAt (fun b : ℝ => g (t + b)) (deriv g t) 0 :=
    HasDerivAt.comp_const_add t 0 (by rw [add_zero]; exact hd.hasDerivAt)
  have h3 := ((h1.add h2).tendsto_slope_zero_right).neg
  simp only [neg_add_cancel, neg_zero] at h3
  refine h3.congr' ?_
  have h4 : ∀ᶠ b : ℝ in 𝓝[>] 0, b < min t (2*π - t) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min ht.1 (by linarith [ht.2])))
  filter_upwards [h4, self_mem_nhdsWithin] with b hb hb0
  have hb0 : 0 < b := hb0
  have h5 := lt_min_iff.1 hb
  rw [← AddCircle.coe_sub, ← AddCircle.coe_add, EC_coe ht.1.le ht.2.le, EC_coe (by linarith) (by linarith [ht.2]),
    EC_coe (by linarith [ht.1]) (by linarith)]
  simp only [Pi.add_apply, zero_add, sub_zero, add_zero, smul_eq_mul, hg]
  field_simp
  ring

/-- At the kink the second difference of EC is 2qb to first order. -/
theorem EC_kink {q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun b : ℝ => (2 * EC q 0 - EC q (0 - (b:Circ)) - EC q (0 + (b:Circ))) / b) (𝓝[>] 0) (𝓝 (2*q)) := by
  have hπ := Real.pi_pos
  have hs := Plane.sinh_ne hq
  have h1 : HasDerivAt (fun b : ℝ => Real.cosh (q*(π-b)) / Real.sinh (π*q)) (-q) 0 := by
    have h2 : HasDerivAt (fun b : ℝ => q*(π-b)) (-q) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_sub π).const_mul q
    refine (h2.cosh.div_const _).congr_deriv ?_
    rw [sub_zero, mul_comm q π]
    field_simp
  have h3 := (h1.tendsto_slope_zero_right).const_mul (-2)
  rw [show -2 * -q = 2 * q by ring] at h3
  refine h3.congr' ?_
  have h4 : ∀ᶠ b : ℝ in 𝓝[>] 0, b < π := nhdsWithin_le_nhds (Iio_mem_nhds hπ)
  filter_upwards [h4, self_mem_nhdsWithin] with b hb hb0
  have hb0 : 0 < b := hb0
  have h6 := EC_coe (q := q) (le_refl (0:ℝ)) (by positivity : (0:ℝ) ≤ 2*π)
  rw [AddCircle.coe_zero] at h6
  simp only [zero_sub, zero_add, EC_neg, smul_eq_mul]
  rw [EC_coe hb0.le (by linarith), h6]
  field_simp
  ring

theorem int_two {X : Type*} [MeasurableSpace X] {m : Measure X} {f g h : X → ℂ} (hf : Integrable f m) (hg : Integrable g m)
    (hh : Integrable h m) : ∫ p, (2 * f p - g p - h p) ∂m = 2 * ∫ p, f p ∂m - ∫ p, g p ∂m - ∫ p, h p ∂m := by
  rw [integral_sub (f := fun p => 2 * f p - g p) ((hf.const_mul 2).sub hg) hh, integral_sub (hf.const_mul 2) hg,
    integral_const_mul]

end LineS

/-- The kink of S at θ is 2q times the transform of the restriction of m to the line at the phase θ. -/
theorem SS_kink {q : ℝ} (hq : q ≠ 0) (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (θ : Circ) :
    Tendsto (fun b : ℝ => (2 * SS q m θ - SS q m (θ - (b:Circ)) - SS q m (θ + (b:Circ))) / (b:ℂ)) (𝓝[>] 0)
      (𝓝 (2 * q * ML q m θ)) := by
  classical
  have hS : MeasurableSet {p : Circ × ℝ | p.1 = θ} := measurable_fst (measurableSet_singleton θ)
  set F : ℝ → Circ × ℝ → ℂ := fun b p =>
    (((2 * EC q (θ - p.1) - EC q (θ - p.1 - (b:Circ)) - EC q (θ - p.1 + (b:Circ))) / b : ℝ) : ℂ) *
      Complex.exp (q*p.2*Complex.I) with hF
  have e1 : ∀ b : ℝ, (2 * SS q m θ - SS q m (θ - (b:Circ)) - SS q m (θ + (b:Circ))) / (b:ℂ) = ∫ p, F b p ∂m := by
    intro b
    have i0 := SS_int q m θ
    have i1 := SS_int q m (θ - (b:Circ))
    have i2 := SS_int q m (θ + (b:Circ))
    unfold SS
    rw [← int_two i0 i1 i2, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hF]
    rw [show θ - (b:Circ) - p.1 = θ - p.1 - (b:Circ) by abel, show θ + (b:Circ) - p.1 = θ - p.1 + (b:Circ) by abel]
    push_cast
    ring
  have e2 : 2 * q * ML q m θ =
      ∫ p, {p : Circ × ℝ | p.1 = θ}.indicator (fun p => 2 * q * Complex.exp (q*p.2*Complex.I)) p ∂m := by
    unfold ML
    rw [integral_indicator hS, integral_const_mul]
  rw [e2]
  simp only [e1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * |q|) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun b => Continuous.aestronglyMeasurable ?_
    have h := EC_cont q
    simp only [hF]
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have hb : 0 < b := hb
    refine Eventually.of_forall fun p => ?_
    simp only [hF]
    rw [norm_mul, Plane.norm_osc, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hb, div_le_iff₀ hb]
    have h1 := EC_lip hq (θ - p.1) (θ - p.1 - (b:Circ))
    have h2 := EC_lip hq (θ - p.1) (θ - p.1 + (b:Circ))
    have h3 := norm_coe_le b
    rw [sub_sub_cancel] at h1
    rw [sub_add_cancel_left, norm_neg] at h2
    rw [abs_of_pos hb] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg q)
    rw [show 2 * EC q (θ - p.1) - EC q (θ - p.1 - (b:Circ)) - EC q (θ - p.1 + (b:Circ)) =
      (EC q (θ - p.1) - EC q (θ - p.1 - (b:Circ))) + (EC q (θ - p.1) - EC q (θ - p.1 + (b:Circ))) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith
  · refine Eventually.of_forall fun p => ?_
    by_cases hp : p.1 = θ
    · have h1 : p ∈ {p : Circ × ℝ | p.1 = θ} := hp
      rw [indicator_of_mem h1]
      have h3 := ((Complex.continuous_ofReal.tendsto _).comp (EC_kink hq)).mul_const (Complex.exp (q*p.2*Complex.I))
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h3
      refine h3.congr fun b => ?_
      simp only [hF, Function.comp_apply, hp, sub_self]
    · have h1 : p ∉ {p : Circ × ℝ | p.1 = θ} := hp
      rw [indicator_of_notMem h1]
      have h3 := ((Complex.continuous_ofReal.tendsto _).comp (EC_diff2 q (sub_ne_zero.2 (Ne.symm hp)))).mul_const
        (Complex.exp (q*p.2*Complex.I))
      rw [Complex.ofReal_zero, zero_mul] at h3
      exact h3

/-! ### A bound of ell that does not depend on the phase -/

namespace LineS

/-- |ell θ x| ≤ eB x for every phase θ. -/
def eB (x : ℝ) : ℝ := Real.exp (-|x|) + |Real.log (1 - Real.exp (-|x|))|

theorem ell_bd (θ : Circ) {x : ℝ} (hx : x ≠ 0) : |ell θ x| ≤ eB x := by
  have hx' := abs_pos.2 hx
  have h1 := ell_le θ hx'
  have h2 := ell_ge θ hx'
  have h3 := neg_abs_le (Real.log (1 - Real.exp (-|x|)))
  have h4 := Real.exp_pos (-|x|)
  have h5 := abs_nonneg (Real.log (1 - Real.exp (-|x|)))
  rw [← ell_even]
  unfold eB
  rw [abs_le]; constructor <;> linarith

theorem exp_abs_int : Integrable fun x : ℝ => Real.exp (-|x|) := by
  refine (laplace_shift one_pos 0 0).1.norm.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp

theorem eB_le {x : ℝ} (hx : x ≠ 0) :
    eB x ≤ 3 * Real.exp (-|x|) + (Icc (-1:ℝ) 1).indicator (fun x => 1 + |Real.log x|) x := by
  have hx' := abs_pos.2 hx
  have h0 := Real.exp_pos (-|x|)
  have h1 : Real.exp (-|x|) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : 0 < 1 - Real.exp (-|x|) := by linarith
  have h3 : Real.log (1 - Real.exp (-|x|)) ≤ 0 := Real.log_nonpos h2.le (by linarith)
  have h4 : Real.exp |x| * Real.exp (-|x|) = 1 := by rw [← Real.exp_add]; simp
  have h5 := Real.add_one_le_exp |x|
  unfold eB
  rw [abs_of_nonpos h3]
  by_cases h : |x| ≤ 1
  · rw [indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from abs_le.1 h)]
    have h6 : |x| / (1 + |x|) ≤ 1 - Real.exp (-|x|) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h7 := Real.log_le_log (by positivity) h6
    rw [Real.log_div hx'.ne' (by positivity), Real.log_abs] at h7
    have h8 := Real.log_le_sub_one_of_pos (show 0 < 1 + |x| by linarith)
    have h9 := neg_abs_le (Real.log x)
    linarith
  · rw [indicator_of_notMem (show x ∉ Icc (-1:ℝ) 1 from fun h6 => h (abs_le.2 h6))]
    rw [not_le] at h
    have h6 := Real.one_sub_inv_le_log_of_pos h2
    have h7 : Real.exp (-|x|) ≤ 1/2 := by nlinarith
    have h8 : (1 - Real.exp (-|x|))⁻¹ ≤ 1 + 2 * Real.exp (-|x|) := by
      rw [inv_le_iff_one_le_mul₀ h2]
      nlinarith
    linarith

theorem eB_int : Integrable eB := by
  have h1 : IntegrableOn (fun x : ℝ => 1 + |Real.log x|) (Icc (-1:ℝ) 1) := by
    have h2 : IntervalIntegrable Real.log volume (-1) 1 := intervalIntegral.intervalIntegrable_log'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at h2
    exact (integrableOn_const (by simp)).add h2.abs
  have h3 := (exp_abs_int.const_mul 3).add ((integrable_indicator_iff measurableSet_Icc).2 h1)
  refine h3.mono' ?_ ?_
  · unfold eB
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    rw [Real.norm_of_nonneg (by unfold eB; positivity)]
    exact eB_le hx

theorem ell_meas_x (θ : Circ) : Measurable fun x : ℝ => ell θ x := by
  have h : Measurable fun x : ℝ => (θ, x) := by fun_prop
  have h1 := ell_meas.comp h
  simpa only [Function.comp_def] using h1

/-- For every phase the function ell θ is integrable. -/
theorem ell_int_x (θ : Circ) : Integrable (ell θ) := by
  refine eB_int.mono' (ell_meas_x θ).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  exact ell_bd θ hx

theorem ell_neg (θ : Circ) : ell (-θ) = ell θ := by
  funext x; unfold ell; rw [UCirc_neg]

theorem ell_cont_θ {x : ℝ} (hx : x ≠ 0) : Continuous fun θ : Circ => ell θ x := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have h1 : Continuous fun θ : Circ => UCirc θ |x| :=
    (circJoint h2).U_cont.comp_continuous (f := fun θ : Circ => (θ, |x|)) (by fun_prop) fun θ => ⟨mem_univ _, abs_pos.2 hx⟩
  simp only [UCirc_abs] at h1
  exact h1.sub continuous_const

/-! ### The transform of ell -/

theorem ell_ft_cont (q : ℝ) : Continuous fun θ : Circ => Plane.ft (ell θ) q := by
  unfold Plane.ft
  refine continuous_of_dominated (bound := eB) (fun θ => (Plane.ft_int (ell_int_x θ) q).aestronglyMeasurable) (fun θ => ?_)
    eB_int ?_
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    rw [norm_mul, Plane.norm_osc, one_mul, Complex.norm_real]
    exact ell_bd θ hx
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    have h := ell_cont_θ hx
    fun_prop

theorem Th'_abs {c s : ℝ} (h0 : 0 < c) (h1 : c < 1) (hs : |s| < π*c) (x : ℝ) :
    |Th' x s| ≤ π / Real.sin (π*c) * Plane.KK c x := by
  have hπ := Real.pi_pos
  have h2 := Plane.KK_den_pos h0 h1 x
  have h3 := Plane.sin_pos' h0 h1
  have h4 : Real.cos (π*c) ≤ Real.cos s := by
    rw [← Real.cos_abs s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (by nlinarith) hs.le
  have h5 : 0 < Real.cosh x + Real.cos s := by linarith
  have e : π / Real.sin (π*c) * Plane.KK c x = 1 / (2 * (Real.cosh x + Real.cos (π*c))) := by
    unfold Plane.KK; field_simp
  rw [e]
  unfold Th'
  rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * (Real.cosh x + Real.cos s))]
  exact div_le_div₀ zero_le_one (Real.abs_sin_le_one s) (by positivity) (by linarith)

theorem Th'_meas (s : ℝ) : Measurable fun x => Th' x s := by unfold Th'; fun_prop

/-- The derivative in the phase of the transform of ell. -/
theorem ell_ft_deriv (q : ℝ) {s : ℝ} (hs : |s| < π) :
    HasDerivAt (fun s : ℝ => Plane.ft (ell ((π+s : ℝ) : Circ)) q) (-(π * Plane.Sh (s/π) q : ℝ) : ℂ) s := by
  have hπ := Real.pi_pos
  obtain ⟨c, hc1, hc2⟩ := exists_between (show |s| / π < 1 by rwa [div_lt_one hπ])
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc1
  have hsc : |s| < π*c := by rwa [div_lt_iff₀ hπ, mul_comm] at hc1
  have hn : {t : ℝ | |t| < π*c} ∈ 𝓝 s := (isOpen_lt continuous_abs continuous_const).mem_nhds hsc
  have hce : Continuous fun x : ℝ => Complex.exp (q * x * Complex.I) := by fun_prop
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ) (x₀ := s)
    (s := {t : ℝ | |t| < π*c})
    (F := fun (t : ℝ) (x : ℝ) => Complex.exp (q * x * Complex.I) * (ell ((π+t : ℝ) : Circ) x : ℂ))
    (F' := fun (t : ℝ) (x : ℝ) => Complex.exp (q * x * Complex.I) * (Th' x t : ℂ))
    (bound := fun x => π / Real.sin (π*c) * Plane.KK c x) hn
    (Eventually.of_forall fun t => (Plane.ft_int (ell_int_x _) q).aestronglyMeasurable) (Plane.ft_int (ell_int_x _) q)
    (hce.aestronglyMeasurable.mul (Complex.measurable_ofReal.comp (Th'_meas s)).aestronglyMeasurable)
    (Eventually.of_forall fun x t ht => by
      rw [norm_mul, Plane.norm_osc, one_mul, Complex.norm_real]
      exact Th'_abs hc0 hc2 ht x)
    ((Plane.KK_integrable hc0 hc2).const_mul _)
    (Eventually.of_forall fun x t ht => by
      have h2 : |t| < π := lt_trans ht (mul_lt_of_lt_one_right hπ hc2)
      have h3 := (Th_deriv (den_pos' h2 x)).sub_const (|x| / 2 - Real.log 2)
      have h4 : HasDerivAt (fun t : ℝ => ell ((π+t : ℝ) : Circ) x) (Th' x t) t := by
        refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        beta_reduce
        unfold ell; rw [Th_eq]
      exact h4.ofReal_comp.const_mul _)
  refine h1.2.congr_deriv ?_
  have e1 : (fun x => Th' x s) = fun x => (-π) * Plane.KK (s/π) x := by
    funext x
    rw [neg_mul, ← Th'_KK, mul_div_cancel₀ s hπ.ne']
  change Plane.ft (fun x => Th' x s) q = _
  rw [e1, Plane.ft_smul, Plane.ft_KK (by rwa [abs_div, abs_of_pos hπ, div_lt_one hπ])]
  push_cast; ring

/-- Every phase is π + s or -(π + s) for some 0 ≤ s ≤ π. -/
theorem phase_rep (θ : Circ) : ∃ s ∈ Icc 0 π, θ = ((π+s : ℝ) : Circ) ∨ θ = -((π+s : ℝ) : Circ) := by
  have h1 := secC_coe θ
  have h2 : secC θ ∈ Ioc 0 (0 + 2*π) := (AddCircle.equivIoc (2*π) 0 θ).2
  have h3 := h2.2.trans_eq (zero_add _)
  rcases le_total π (secC θ) with h | h
  · refine ⟨secC θ - π, ⟨by linarith, by linarith⟩, Or.inl ?_⟩
    rw [add_sub_cancel, h1]
  · refine ⟨π - secC θ, ⟨by linarith, by linarith [h2.1]⟩, Or.inr ?_⟩
    rw [← AddCircle.coe_neg, ← h1]
    rw [← sub_eq_zero, ← AddCircle.coe_sub]
    exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨1, by rw [zsmul_eq_mul, h1]; push_cast; ring⟩

/-- Up to a term that does not depend on θ the transform of ell θ is -(π/q) EC q θ. -/
theorem ell_ft {q : ℝ} (hq : q ≠ 0) (θ₁ θ₂ : Circ) :
    Plane.ft (ell θ₁) q - Plane.ft (ell θ₂) q = -((π/q : ℝ) : ℂ) * (EC q θ₁ - EC q θ₂) := by
  have hπ := Real.pi_pos
  have hsh := Plane.sinh_ne hq
  set G : Circ → ℂ := fun θ => Plane.ft (ell θ) q + ((π/q : ℝ) : ℂ) * (EC q θ : ℂ) with hG
  have hGc : Continuous G := (ell_ft_cont q).add (continuous_const.mul (Complex.continuous_ofReal.comp (EC_cont q)))
  have hcoe : Continuous fun s : ℝ => ((π+s : ℝ) : Circ) := (AddCircle.continuous_mk' (2*π)).comp (by fun_prop)
  have h1 : ∀ s ∈ Icc 0 π, G ((π+s : ℝ) : Circ) = G ((π+0 : ℝ) : Circ) := by
    refine constant_of_has_deriv_right_zero (f := fun s : ℝ => G ((π+s : ℝ) : Circ)) (hGc.comp hcoe).continuousOn
      fun s hs => ?_
    have h2 : |s| < π := by rw [abs_of_nonneg hs.1]; exact hs.2
    have h3 : HasDerivAt (fun s : ℝ => EC q ((π+s : ℝ) : Circ)) (q * Real.sinh (q*s) / Real.sinh (π*q)) s := by
      have h4 : HasDerivAt (fun s : ℝ => Real.cosh (q*s) / Real.sinh (π*q)) (q * Real.sinh (q*s) / Real.sinh (π*q)) s := by
        have h5 : HasDerivAt (fun s : ℝ => q*s) q s := by simpa using (hasDerivAt_id s).const_mul q
        exact (h5.cosh.div_const _).congr_deriv (by rw [mul_comm])
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h2] with t ht
      exact EC_pi (le_of_lt ht)
    refine (((ell_ft_deriv q h2).add (h3.ofReal_comp.const_mul ((π/q : ℝ) : ℂ))).congr_deriv ?_).hasDerivWithinAt
    unfold Plane.Sh
    rw [ite_eq_right hq, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero]
    congr 1
    rw [mul_div_cancel₀ s hπ.ne', mul_comm s q]
    field_simp
    ring
  have h2 : ∀ θ, G (-θ) = G θ := fun θ => by simp only [hG, ell_neg, EC_neg]
  have h3 : ∀ θ, G θ = G ((π+0 : ℝ) : Circ) := by
    intro θ
    obtain ⟨s, hs, h | h⟩ := phase_rep θ
    · rw [h, h1 s hs]
    · rw [h, h2, h1 s hs]
  have h4 := (h3 θ₁).trans (h3 θ₂).symm
  simp only [hG] at h4
  linear_combination h4

/-! ### The potential at two phases -/

theorem ell_prod_m (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (θ : Circ) :
    Integrable (fun z : ℝ × (Circ × ℝ) => ell (θ - z.2.1) (z.1 - z.2.2)) ((volume : Measure ℝ).prod m) := by
  have h : Measurable fun z : ℝ × (Circ × ℝ) => (θ - z.2.1, z.1 - z.2.2) := by fun_prop
  have hm : Measurable fun z : ℝ × (Circ × ℝ) => ell (θ - z.2.1) (z.1 - z.2.2) := by
    have h1 := ell_meas.comp h
    simpa only [Function.comp_def] using h1
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun p => (ell_int_x (θ - p.1)).comp_sub_right p.2, ?_⟩
  refine (integrable_const (∫ x, eB x)).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact (hm.norm.aestronglyMeasurable (μ := (volume : Measure ℝ).prod m)).prod_swap.integral_prod_right'
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have e := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun x => ‖ell (θ - p.1) x‖) p.2
    refine e.trans_le (integral_mono_ae (ell_int_x _).norm eB_int ?_)
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    exact ell_bd _ hx

/-- For every phase the potential converges absolutely at almost every x. -/
theorem ker_int (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (θ : Circ) :
    ∀ᵐ x : ℝ, Integrable (fun p => ell (θ - p.1) (x - p.2)) m ∧ Integrable (fun p => kerCyl θ x (Sum.inl p)) m := by
  filter_upwards [(ell_prod_m m θ).prod_right_ae] with x hx
  refine ⟨hx, ?_⟩
  have h : Integrable (fun p : Circ × ℝ => (|x - p.2| - |p.2|) / 2) m := by
    refine (integrable_const (|x| / 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_two]
    have h1 := abs_abs_sub_abs_le_abs_sub (x - p.2) (-p.2)
    rw [abs_neg, sub_neg_eq_add, sub_add_cancel] at h1
    linarith
  refine (hx.add h).congr (Eventually.of_forall fun p => ?_)
  change ell (θ - p.1) (x - p.2) + (|x - p.2| - |p.2|) / 2 = UCirc (θ - p.1) (x - p.2) - (|p.2| / 2 - Real.log 2)
  unfold ell; ring

/-- At almost every x the ends and the linear parts cancel in V(θ₁,x) - V(θ₂,x). -/
theorem VC_sub (μ : Measure Cyl) [IsFiniteMeasure μ] (θ₁ θ₂ : Circ) : ∀ᵐ x : ℝ,
    VC μ θ₁ x - VC μ θ₂ x = ∫ p, (ell (θ₁ - p.1) (x - p.2) - ell (θ₂ - p.1) (x - p.2)) ∂(mC μ) := by
  filter_upwards [ker_int (mC μ) θ₁, ker_int (mC μ) θ₂] with x a1 a2
  have e : ∀ p : Circ × ℝ, kerCyl θ₁ x (Sum.inl p) - kerCyl θ₂ x (Sum.inl p) =
      ell (θ₁ - p.1) (x - p.2) - ell (θ₂ - p.1) (x - p.2) := by
    intro p
    change (UCirc (θ₁ - p.1) (x - p.2) - (|p.2| / 2 - Real.log 2)) -
      (UCirc (θ₂ - p.1) (x - p.2) - (|p.2| / 2 - Real.log 2)) = _
    unfold ell; ring
  have h := integral_sub a1.2 a2.2
  rw [integral_congr_ae (Eventually.of_forall e)] at h
  unfold VC
  rw [(cyl_integral a1.2).2, (cyl_integral a2.2).2, h]
  simp only [kerCyl]
  ring

end LineS

/-- For every pair of phases the difference of the potentials is integrable in x, and its transform at q ≠ 0 is -(π/q) times
the difference of S. -/
theorem VC_tr (μ : Measure Cyl) [IsFiniteMeasure μ] (θ₁ θ₂ : Circ) : Integrable (fun x => VC μ θ₁ x - VC μ θ₂ x) ∧
    ∀ q : ℝ, q ≠ 0 →
      Plane.ft (fun x => VC μ θ₁ x - VC μ θ₂ x) q = -((π/q : ℝ) : ℂ) * (SS q (mC μ) θ₁ - SS q (mC μ) θ₂) := by
  set m := mC μ with hm
  have hE := (ell_prod_m m θ₁).sub (ell_prod_m m θ₂)
  have hV := VC_sub μ θ₁ θ₂
  constructor
  · refine hE.integral_prod_left.congr ?_
    filter_upwards [hV] with x hx
    rw [hx]; rfl
  · intro q hq
    have h1 : Integrable (Function.uncurry fun (x : ℝ) (p : Circ × ℝ) => Complex.exp (q * x * Complex.I) *
        ((ell (θ₁ - p.1) (x - p.2) - ell (θ₂ - p.1) (x - p.2) : ℝ) : ℂ)) ((volume : Measure ℝ).prod m) := by
      have hc : Continuous fun z : ℝ × (Circ × ℝ) => Complex.exp (q * z.1 * Complex.I) := by fun_prop
      exact hE.ofReal.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun z => (Plane.norm_osc q z.1).le)
    have h2 : ∀ p : Circ × ℝ, ∫ x : ℝ, Complex.exp (q * x * Complex.I) *
        ((ell (θ₁ - p.1) (x - p.2) - ell (θ₂ - p.1) (x - p.2) : ℝ) : ℂ) =
        -((π/q : ℝ) : ℂ) * ((EC q (θ₁ - p.1) : ℂ) * Complex.exp (q*p.2*Complex.I) -
          (EC q (θ₂ - p.1) : ℂ) * Complex.exp (q*p.2*Complex.I)) := by
      intro p
      have h3 := ell_ft hq (θ₁ - p.1) (θ₂ - p.1)
      unfold Plane.ft at h3
      rw [← integral_sub (Plane.ft_int (ell_int_x _) q) (Plane.ft_int (ell_int_x _) q)] at h3
      have h4 := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun x : ℝ => Complex.exp (q * x * Complex.I) *
        (ell (θ₁ - p.1) x : ℂ) - Complex.exp (q * x * Complex.I) * (ell (θ₂ - p.1) x : ℂ)) p.2
      rw [← sub_mul, ← mul_assoc, ← h3, ← h4, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      have h5 : Complex.exp (q * x * Complex.I) =
          Complex.exp (q * ((x - p.2 : ℝ) : ℂ) * Complex.I) * Complex.exp (q*p.2*Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h5]; push_cast; ring
    have h3 : Plane.ft (fun x => VC μ θ₁ x - VC μ θ₂ x) q = ∫ x : ℝ, ∫ p, Complex.exp (q * x * Complex.I) *
        ((ell (θ₁ - p.1) (x - p.2) - ell (θ₂ - p.1) (x - p.2) : ℝ) : ℂ) ∂m := by
      unfold Plane.ft
      refine integral_congr_ae ?_
      filter_upwards [hV] with x hx
      rw [hx, integral_const_mul, integral_complex_ofReal]
    rw [h3, integral_integral_swap h1, integral_congr_ae (Eventually.of_forall h2), integral_const_mul,
      integral_sub (SS_int q m θ₁) (SS_int q m θ₂)]
    rfl

#print axioms EC_coe
#print axioms EC_pi
#print axioms EC_neg
#print axioms EC_cont
#print axioms EC_lip
#print axioms SS_int
#print axioms SS_cont
#print axioms SS_neg
#print axioms SS_kink
#print axioms VC_tr
end XXZ.AnnalsGibbs.TBA.Ang
end
