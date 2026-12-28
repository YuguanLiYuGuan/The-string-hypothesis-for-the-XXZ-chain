import AnnalsGibbs.ClaudeTBALineD
import AnnalsGibbs.ClaudeTBAKKer
import AnnalsGibbs.ClaudeTBAAna
import AnnalsGibbs.ClaudeTBAPos
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
Transforms in x of the derivative of the potential in the phase, and (5.27).  At the phase t, 0 < t < 2π, the kernel
sin t/(2(cosh x - cos t)) has the transform π sinh(q(π-t))/sinh(πq), which is -(π/q) times the derivative of EC in the phase.
So the differences of S are the integrals of the transforms of ∂_θV.  If ∂_θV is given on the strip |y| < πc around the phase
π - a by (5.23) and (5.24), then the transform of every term is known, and integration in y gives S on the closed strip.
The auxiliary statements are in the namespace StripT.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim

/-! ### The kernel at a fixed phase -/

namespace StripT

theorem Th'_fun {y : ℝ} : (fun x => Th' x y) = fun x => (-π) * Plane.KK (y / π) x := by
  funext x
  have h := Th'_KK x (y / π)
  rw [mul_div_cancel₀ y Real.pi_ne_zero] at h
  rw [h]; ring

/-- The transform of Th'(·,y) for |y| < π. -/
theorem Th'_tr {y : ℝ} (hy : |y| < π) {q : ℝ} (hq : q ≠ 0) : Integrable (fun x => Th' x y) ∧
    Plane.ft (fun x => Th' x y) q = ((-(π * Real.sinh (q*y) / Real.sinh (π*q)) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have h1 : |y / π| < 1 := by rwa [abs_div, abs_of_pos hπ, div_lt_one hπ]
  rw [Th'_fun]
  refine ⟨(Plane.ci_KK h1.le).int.const_mul _, ?_⟩
  rw [Plane.ft_smul, Plane.ft_KK h1, Plane.Sh, ite_eq_right hq, mul_div_cancel₀ y hπ.ne', mul_comm y q,
    ← Complex.ofReal_mul]
  congr 1; ring

end StripT
open StripT

/-- The kernel at the phase t, 0 < t < 2π, is integrable in x with the transform π sinh(q(π-t))/sinh(πq). -/
theorem kV_tr {t : ℝ} (h0 : 0 < t) (h1 : t < 2*π) {q : ℝ} (hq : q ≠ 0) : Integrable (kV (t : Circ)) ∧
    Plane.ft (kV (t : Circ)) q = ((π * Real.sinh (q*(π-t)) / Real.sinh (π*q) : ℝ) : ℂ) := by
  have e : kV (t : Circ) = fun x => Th' x (t - π) := by
    funext x; rw [← kV_pi, add_sub_cancel]
  obtain ⟨h2, h3⟩ := Th'_tr (y := t - π) (abs_lt.2 ⟨by linarith, by linarith⟩) hq
  rw [e]
  refine ⟨h2, h3.trans ?_⟩
  rw [show q*(π-t) = -(q*(t-π)) by ring, Real.sinh_neg]
  congr 1; ring

namespace StripT

/-- The kernel vanishes at the phase 0. -/
theorem kV_zero (x : ℝ) : kV 0 x = 0 := by
  have h := kV_coe 0 x
  rwa [Real.sin_zero, zero_div] at h

theorem kV_meas : Measurable fun p : Circ × ℝ => kV p.1 p.2 := by
  unfold kV
  have h : Continuous fun p : Circ × ℝ => ((AddCircle.toCircle p.1 : Circle) : ℂ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)
  have h1 : Continuous fun p : Circ × ℝ => ((AddCircle.toCircle p.1 : Circle) : ℂ).im := Complex.continuous_im.comp h
  have h2 : Continuous fun p : Circ × ℝ => 2 * (Real.cosh p.2 - ((AddCircle.toCircle p.1 : Circle) : ℂ).re) :=
    continuous_const.mul ((Real.continuous_cosh.comp continuous_snd).sub (Complex.continuous_re.comp h))
  exact h1.measurable.div h2.measurable

/-- ∫ |K_c| = |c|. -/
theorem KK_abs {c : ℝ} (hc : |c| < 1) : ∫ x, |Plane.KK c x| = |c| := by
  have h0 : ∀ c : ℝ, 0 < c → c < 1 → ∫ x, |Plane.KK c x| = c := fun c h0 h1 => by
    have h2 := Plane.fourier_KK h0 h1 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h2
    rw [integral_complex_ofReal, Plane.Sh, ite_eq_left rfl] at h2
    have h3 : ∫ x, |Plane.KK c x| = ∫ x, Plane.KK c x :=
      integral_congr_ae (Eventually.of_forall fun x => abs_of_pos (Plane.KK_pos h0 h1 x))
    exact h3.trans (Complex.ofReal_injective h2)
  have h1 := abs_lt.1 hc
  rcases lt_trichotomy c 0 with h | rfl | h
  · have h2 := h0 (-c) (by linarith) (by linarith)
    simp only [Plane.KK_odd, abs_neg] at h2
    rw [h2, abs_of_neg h]
  · simp [Plane.KK_zero']
  · rw [h0 c h h1.2, abs_of_pos h]

/-- A point of the circle is 0 or has a representative in (0,2π). -/
theorem circ_rep (θ : Circ) : θ = 0 ∨ ∃ t : ℝ, 0 < t ∧ t < 2*π ∧ θ = (t : Circ) := by
  have h : θ ∈ ((↑) : ℝ → Circ) '' Ico 0 (0 + 2*π) := by
    rw [AddCircle.coe_image_Ico_eq]; exact mem_univ _
  obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := h
  rw [zero_add] at h2
  rcases h1.eq_or_lt with rfl | h3
  · exact Or.inl (AddCircle.coe_zero _)
  · exact Or.inr ⟨t, h3, h2, rfl⟩

/-- The kernel is integrable at every phase, with the L¹ norm at most π. -/
theorem kV_int (θ : Circ) : Integrable (kV θ) ∧ ∫ x, |kV θ x| ≤ π := by
  have hπ := Real.pi_pos
  rcases circ_rep θ with rfl | ⟨t, h0, h1, rfl⟩
  · rw [show kV 0 = fun _ => 0 from funext kV_zero]
    exact ⟨integrable_zero _ _ _, by simpa using hπ.le⟩
  · refine ⟨(kV_tr h0 h1 one_ne_zero).1, ?_⟩
    have h2 : |(t - π) / π| < 1 := by
      rw [abs_div, abs_of_pos hπ, div_lt_one hπ, abs_lt]; constructor <;> linarith
    have e : ∀ x, |kV (t : Circ) x| = π * |Plane.KK ((t - π) / π) x| := fun x => by
      have h3 := Th'_KK x ((t - π) / π)
      rw [mul_div_cancel₀ (t - π) hπ.ne', ← kV_pi, add_sub_cancel] at h3
      rw [h3, abs_neg, abs_mul, abs_of_pos hπ]
    simp only [e]
    rw [integral_const_mul, KK_abs h2]
    exact mul_le_of_le_one_right hπ.le h2.le

end StripT

/-! ### The derivative of a potential in the phase -/

namespace StripT

/-- The kernel is integrable on ℝ × m for every finite measure m. -/
theorem KV_prod (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (θ : Circ) :
    Integrable (fun z : ℝ × (Circ × ℝ) => kV (θ - z.2.1) (z.1 - z.2.2)) ((volume : Measure ℝ).prod m) := by
  have hm : Measurable fun z : ℝ × (Circ × ℝ) => kV (θ - z.2.1) (z.1 - z.2.2) := by
    have h : Measurable fun z : ℝ × (Circ × ℝ) => (θ - z.2.1, z.1 - z.2.2) := by fun_prop
    have h0 := kV_meas.comp h
    exact h0
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun p => (kV_int (θ - p.1)).1.comp_sub_right p.2, ?_⟩
  have e : (fun p : Circ × ℝ => ∫ x, ‖kV (θ - p.1) (x - p.2)‖) = fun p => ∫ x, |kV (θ - p.1) x| := by
    funext p
    exact integral_sub_right_eq_self (fun x => ‖kV (θ - p.1) x‖) p.2
  rw [e]
  refine (integrable_const π).mono' ?_ (Eventually.of_forall fun p => ?_)
  · have h1 : Measurable fun z : (Circ × ℝ) × ℝ => |kV (θ - z.1.1) z.2| := by
      have h : Measurable fun z : (Circ × ℝ) × ℝ => (θ - z.1.1, z.2) := by fun_prop
      have h0 := continuous_abs.measurable.comp (kV_meas.comp h)
      exact h0
    exact (h1.stronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact (kV_int _).2

end StripT

/-- The derivative in the phase of the potential is integrable in x at every phase. -/
theorem KV_int (μ : Measure Cyl) [IsFiniteMeasure μ] (θ : Circ) : Integrable (KV μ θ) :=
  (KV_prod (mC μ) θ).integral_prod_left

namespace StripT

/-- The transform of the kernel, as a function of the phase. -/
def kH (q : ℝ) (θ : Circ) : ℂ := Plane.ft (kV θ) q

theorem kH_meas (q : ℝ) : StronglyMeasurable (kH q) := by
  unfold kH Plane.ft
  have h1 : Measurable fun z : Circ × ℝ => Complex.exp (q * z.2 * Complex.I) * (kV z.1 z.2 : ℂ) := by
    have h2 : Continuous fun z : Circ × ℝ => Complex.exp (q * z.2 * Complex.I) := by fun_prop
    have h3 := h2.measurable.mul (Complex.measurable_ofReal.comp kV_meas)
    exact h3
  exact h1.stronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ))

/-- It is bounded by π. -/
theorem kH_le (q : ℝ) (θ : Circ) : ‖kH q θ‖ ≤ π := (Smooth.ft_norm (kV_int θ).1 q).trans (kV_int θ).2

/-- The transform of the derivative of the potential. -/
theorem KV_ft (μ : Measure Cyl) [IsFiniteMeasure μ] (θ : Circ) (q : ℝ) :
    Plane.ft (KV μ θ) q = ∫ p, kH q (θ - p.1) * Complex.exp (q * p.2 * Complex.I) ∂(mC μ) := by
  have h1 : Integrable (Function.uncurry fun (x : ℝ) (p : Circ × ℝ) =>
      Complex.exp (q * x * Complex.I) * (kV (θ - p.1) (x - p.2) : ℂ)) ((volume : Measure ℝ).prod (mC μ)) := by
    have h2 : Continuous fun z : ℝ × (Circ × ℝ) => Complex.exp (q * z.1 * Complex.I) := by fun_prop
    exact (KV_prod (mC μ) θ).ofReal.bdd_mul (c := 1) h2.aestronglyMeasurable
      (Eventually.of_forall fun z => (Plane.norm_osc q z.1).le)
  have e1 : ∀ x : ℝ, Complex.exp (q * x * Complex.I) * (KV μ θ x : ℂ) =
      ∫ p, Complex.exp (q * x * Complex.I) * (kV (θ - p.1) (x - p.2) : ℂ) ∂(mC μ) := fun x => by
    rw [integral_const_mul, integral_complex_ofReal]; rfl
  unfold Plane.ft
  rw [integral_congr_ae (Eventually.of_forall e1), integral_integral_swap h1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  have e2 : ∀ x : ℝ, Complex.exp (q * x * Complex.I) * (kV (θ - p.1) (x - p.2) : ℂ) = Complex.exp (q * p.2 * Complex.I) *
      (Complex.exp (q * ((x - p.2 : ℝ) : ℂ) * Complex.I) * (kV (θ - p.1) (x - p.2) : ℂ)) := fun x => by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [integral_congr_ae (Eventually.of_forall e2), integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ => Complex.exp (q * (x : ℂ) * Complex.I) * (kV (θ - p.1) x : ℂ)) p.2, mul_comm]
  rfl

end StripT

/-! ### The function S -/

namespace StripT

private theorem norm_lo {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) : ‖(t : Circ)‖ = t := by
  have hπ := Real.pi_pos
  have h2 : 2*π ≠ 0 := by positivity
  have h5 : |2*π| / 2 = π := by rw [abs_of_pos (by positivity)]; ring
  have h3 : ‖(t : Circ)‖ = |t| := (AddCircle.norm_coe_eq_abs_iff (2*π) h2).2 (by rwa [h5, abs_of_nonneg h0])
  rw [h3, abs_of_nonneg h0]

private theorem norm_hi {t : ℝ} (h0 : π ≤ t) (h1 : t ≤ 2*π) : ‖(t : Circ)‖ = 2*π - t := by
  have h4 : (t : Circ) = -((2*π - t : ℝ) : Circ) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, neg_neg]
  rw [h4, norm_neg, norm_lo (by linarith) (by linarith)]

private theorem ec_coe {q t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2*π) :
    EC q (t : Circ) = Real.cosh (q*(π-t)) / Real.sinh (π*q) := by
  unfold EC
  rcases le_total t π with h | h
  · rw [norm_lo h0 h]
  · rw [norm_hi h h1, ← Real.cosh_neg, show -(q * (π - (2*π - t))) = q * (π - t) by ring]

private theorem ec_cont (q : ℝ) : Continuous (EC q) := by
  unfold EC
  exact (Real.continuous_cosh.comp (continuous_const.mul (continuous_const.sub continuous_norm))).div_const _

private theorem ec_le (q : ℝ) (θ : Circ) : |EC q θ| ≤ Real.cosh (π*q) / |Real.sinh (π*q)| := by
  have hπ := Real.pi_pos
  have h1 : ‖θ‖ ≤ π := by
    have h2 := AddCircle.norm_le_half_period (2*π) (x := θ) (by positivity)
    rw [abs_of_pos (by positivity)] at h2
    linarith
  have h3 := norm_nonneg θ
  unfold EC
  rw [abs_div, abs_of_pos (Real.cosh_pos _)]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, mul_comm, abs_of_pos hπ]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)

theorem phase_cont (φ : Circ) : Continuous fun t : ℝ => φ + (t : Circ) :=
  continuous_const.add (AddCircle.continuous_mk' (2*π))

theorem kH_phase (q : ℝ) (φ : Circ) (s₁ s₂ : ℝ) : IntervalIntegrable (fun t : ℝ => kH q (φ + (t : Circ))) volume s₁ s₂ := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc s₁ s₂)) := Real.isFiniteMeasure_restrict_Ioc _ _
  refine (integrable_const π).mono' ?_ (Eventually.of_forall fun t => kH_le q _)
  exact ((kH_meas q).comp_measurable (phase_cont φ).measurable).aestronglyMeasurable

/-- The increment of EC in the phase is an integral of the transform of the kernel. -/
theorem EC_kH {q : ℝ} (hq : q ≠ 0) (φ : Circ) (s₁ s₂ : ℝ) :
    ((EC q (φ + (s₂ : Circ)) : ℝ) : ℂ) - ((EC q (φ + (s₁ : Circ)) : ℝ) : ℂ) =
      -((q/π : ℝ) : ℂ) * ∫ t in s₁..s₂, kH q (φ + (t : Circ)) := by
  have hπ := Real.pi_pos
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective φ
  have hr' : φ = (r : Circ) := hr.symm
  have hS : (range fun n : ℤ => n • (2*π) - r).Countable := countable_range _
  have hc : Continuous fun t : ℝ => ((EC q (φ + (t : Circ)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((ec_cont q).comp (phase_cont φ))
  have h := integral_eq_of_hasDerivAt_off_countable (fun t : ℝ => ((EC q (φ + (t : Circ)) : ℝ) : ℂ))
    (fun t => -((q/π : ℝ) : ℂ) * kH q (φ + (t : Circ))) hS hc.continuousOn (fun t₀ ht => ?_) ((kH_phase q φ s₁ s₂).const_mul _)
  · rw [← h, intervalIntegral.integral_const_mul]
  have h0 : φ + (t₀ : Circ) ≠ 0 := fun h1 => ht.2 (by
    rw [hr', ← AddCircle.coe_add] at h1
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2*π)).1 h1
    exact ⟨n, by change n • (2*π) - r = t₀; rw [hn]; ring⟩)
  obtain ⟨u, u0, u1, hu⟩ := (circ_rep (φ + (t₀ : Circ))).resolve_left h0
  have h1 : HasDerivAt (fun t : ℝ => Real.cosh (q*(π-(u + (t - t₀)))) / Real.sinh (π*q))
      (Real.sinh (q*(π-u)) * (q * -1) / Real.sinh (π*q)) t₀ := by
    have h2 : HasDerivAt (fun t : ℝ => q*(π-(u + (t - t₀)))) (q * -1) t₀ :=
      ((((hasDerivAt_id' t₀).sub_const t₀).const_add u).const_sub π).const_mul q
    have h3 := h2.cosh.div_const (Real.sinh (π*q))
    rwa [sub_self, add_zero] at h3
  have h2 : (fun t : ℝ => ((EC q (φ + (t : Circ)) : ℝ) : ℂ)) =ᶠ[𝓝 t₀]
      fun t => ((Real.cosh (q*(π-(u + (t - t₀)))) / Real.sinh (π*q) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhds (show t₀ - u < t₀ by linarith) (show t₀ < t₀ + (2*π - u) by linarith)] with t ht'
    have e : φ + (t : Circ) = ((u + (t - t₀) : ℝ) : Circ) := by
      rw [AddCircle.coe_add, ← hu, AddCircle.coe_sub]; abel
    rw [e, ec_coe (by linarith [ht'.1]) (by linarith [ht'.2])]
  refine (h1.ofReal_comp.congr_of_eventuallyEq h2).congr_deriv ?_
  unfold kH
  rw [hu, (kV_tr u0 u1 hq).2, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  field_simp

private theorem ss_int (q : ℝ) (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (θ : Circ) :
    Integrable (fun p : Circ × ℝ => (EC q (θ - p.1) : ℂ) * Complex.exp (q * p.2 * Complex.I)) m := by
  have h1 : Continuous fun p : Circ × ℝ => ((EC q (θ - p.1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((ec_cont q).comp (continuous_const.sub continuous_fst))
  have h2 : Continuous fun p : Circ × ℝ => Complex.exp (q * p.2 * Complex.I) := by fun_prop
  refine (integrable_const (Real.cosh (π*q) / |Real.sinh (π*q)|)).mono' (h1.mul h2).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [norm_mul, Plane.norm_osc, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact ec_le q _

/-- The function to which Fubini's theorem is applied. -/
theorem kH_prod (q : ℝ) (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (s₁ s₂ : ℝ) :
    Integrable (Function.uncurry fun (t : ℝ) (p : Circ × ℝ) =>
      kH q (((π+t : ℝ) : Circ) - p.1) * Complex.exp (q * p.2 * Complex.I)) ((volume.restrict (uIoc s₁ s₂)).prod m) := by
  have : IsFiniteMeasure (volume.restrict (uIoc s₁ s₂)) := Real.isFiniteMeasure_restrict_Ioc _ _
  have h1 : Continuous fun z : ℝ × (Circ × ℝ) => ((π+z.1 : ℝ) : Circ) - z.2.1 :=
    ((AddCircle.continuous_mk' (2*π)).comp (continuous_const.add continuous_fst)).sub (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun z : ℝ × (Circ × ℝ) => Complex.exp (q * z.2.2 * Complex.I) := by fun_prop
  have h3 := ((kH_meas q).comp_measurable h1.measurable).mul h2.stronglyMeasurable
  refine (integrable_const π).mono' h3.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  change ‖kH q (((π+z.1 : ℝ) : Circ) - z.2.1) * Complex.exp (q * z.2.2 * Complex.I)‖ ≤ π
  rw [norm_mul, Plane.norm_osc, mul_one]
  exact kH_le q _

end StripT

/-- The difference of S at two phases is the integral of the transforms of the vertical derivatives. -/
theorem SS_KV (μ : Measure Cyl) [IsFiniteMeasure μ] {q : ℝ} (hq : q ≠ 0) (s₁ s₂ : ℝ) :
    IntervalIntegrable (fun t : ℝ => Plane.ft (KV μ ((π+t : ℝ) : Circ)) q) volume s₁ s₂ ∧
    SS q (mC μ) ((π+s₂ : ℝ) : Circ) - SS q (mC μ) ((π+s₁ : ℝ) : Circ) =
      -((q/π : ℝ) : ℂ) * ∫ t in s₁..s₂, Plane.ft (KV μ ((π+t : ℝ) : Circ)) q := by
  have h1 := kH_prod q (mC μ) s₁ s₂
  simp only [KV_ft μ _ q]
  refine ⟨intervalIntegrable_iff.2 h1.integral_prod_left, ?_⟩
  rw [intervalIntegral_integral_swap h1, ← integral_const_mul]
  unfold SS
  rw [← integral_sub (ss_int q (mC μ) _) (ss_int q (mC μ) _)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  have e : ∀ s : ℝ, ((π+s : ℝ) : Circ) - p.1 = ((π : ℝ) : Circ) - p.1 + (s : Circ) := fun s => by
    rw [AddCircle.coe_add]; abel
  simp only [e]
  rw [intervalIntegral.integral_mul_const, ← sub_mul, EC_kH hq, mul_assoc]

/-! ### The strip above and below the phase π - a -/

namespace StripT

/-- The kernel sin(y/c)/(cosh(x/c) + cos(y/c)) = 2π K_{y/(πc)}(x/c). -/
def kW (c y x : ℝ) : ℝ := Real.sin (y/c) / (Real.cosh (x/c) + Real.cos (y/c))

theorem kW_eq {c : ℝ} (hc : 0 < c) (y x : ℝ) : kW c y x = 2*π * Plane.KK (y/(π*c)) (x/c) := by
  have hπ := Real.pi_pos
  unfold kW Plane.KK
  rw [show π * (y/(π*c)) = y/c by field_simp, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : 2*π ≠ 0)]

/-- Its transform is 2πc sinh(qy)/sinh(πqc). -/
theorem kW_tr {c y : ℝ} (hc : 0 < c) (hy : |y| < π*c) {q : ℝ} (hq : q ≠ 0) : Integrable (kW c y) ∧
    Plane.ft (kW c y) q = ((2*π*c * Real.sinh (q*y) / Real.sinh (π*q*c) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have h1 : |y/(π*c)| < 1 := by
    rwa [abs_div, abs_of_pos (mul_pos hπ hc), div_lt_one (mul_pos hπ hc)]
  have e : kW c y = fun x => 2*π * Plane.KK (y/(π*c)) (x/c) := funext fun x => kW_eq hc y x
  rw [e]
  refine ⟨((Plane.ci_KK h1.le).int.comp_div hc.ne').const_mul _, ?_⟩
  rw [Plane.ft_smul]
  have h2 : Plane.ft (fun x => Plane.KK (y/(π*c)) (x/c)) q = (c : ℂ) * Plane.ft (Plane.KK (y/(π*c))) (q*c) := by
    have h3 := Measure.integral_comp_div (fun x : ℝ => Complex.exp (((q*c : ℝ) : ℂ) * x * Complex.I) *
      (Plane.KK (y/(π*c)) x : ℂ)) c
    rw [abs_of_pos hc, Complex.real_smul] at h3
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h3
    beta_reduce
    congr 2
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast; field_simp
  rw [h2, Plane.ft_KK h1, Plane.Sh, ite_eq_right (mul_ne_zero hq hc.ne'), ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [show π * (y/(π*c)) * (q*c) = q*y by field_simp, show π * (q*c) = π*q*c by ring]
  ring

/-- The convolution of an integrable function with the kernel. -/
theorem wW_tr {c y : ℝ} (hc : 0 < c) (hy : |y| < π*c) {W : ℝ → ℝ} (hW : Integrable W) {q : ℝ} (hq : q ≠ 0) :
    Integrable (fun x => ∫ u, W u * kW c y (x - u)) ∧ Plane.ft (fun x => ∫ u, W u * kW c y (x - u)) q =
      ((2*π*c * Real.sinh (q*y) / Real.sinh (π*q*c) : ℝ) : ℂ) * Plane.ft W q := by
  obtain ⟨h1, h2⟩ := kW_tr hc hy hq
  have e : (fun x => ∫ u, W u * kW c y (x - u)) = Plane.conv (kW c y) W := by
    funext x
    exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
  rw [e, ← h2]
  exact ⟨(Plane.conv_L1_le h1 hW).1, Plane.ft_conv h1 hW q⟩

/-- Fourier inversion for the functions with the transforms cosh(yκ)Φ(κ). -/
theorem mulC_tr {b : ℝ} {Φ : ℝ → ℂ} (hΦ : Smooth.Decay b Φ) (hΦc : Continuous Φ) (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ))
    {y : ℝ} (hy : |y| ≤ b) (hi : Integrable fun x => (Smooth.mulC Φ y x).re) (q : ℝ) :
    Plane.ft (fun x => (Smooth.mulC Φ y x).re) q = ((Real.cosh (q*y) : ℝ) : ℂ) * Φ q := by
  have hc : Continuous fun κ : ℝ => ((Real.cosh (y*κ) : ℝ) : ℂ) * Φ κ := by fun_prop
  have h := Smooth.ft_of_inverse hi (dec_int hΦ hy) (Eventually.of_forall fun x => by
    rw [Smooth.mulC_real hΦ hs hy, Complex.ofReal_re, ← Smooth.mulC_real hΦ hs hy]; rfl) (q := q) hc.continuousAt
  rw [h, mul_comm y q]

end StripT

/-- R(y) = ½cosh(qy)/sinh(πq) - ½sinh(qy)Φ(q) - ½Ŵ(q)cosh(qy)/sinh(πqc). -/
def Rs (c : ℝ) (Φ : ℝ → ℂ) (W : ℝ → ℝ) (q y : ℝ) : ℂ := ((Real.cosh (q*y) / (2 * Real.sinh (π*q)) : ℝ) : ℂ) -
  ((Real.sinh (q*y) / 2 : ℝ) : ℂ) * Φ q - ((Real.cosh (q*y) / (2 * Real.sinh (π*q*c)) : ℝ) : ℂ) * Plane.ft W q

namespace StripT

/-- The transform of the vertical derivative at the height y of the strip. -/
def Rg (c : ℝ) (Φ : ℝ → ℂ) (W : ℝ → ℝ) (q y : ℝ) : ℂ := ((-(π/2 * (Real.sinh (q*y) / Real.sinh (π*q))) : ℝ) : ℂ) +
  ((π/2 * Real.cosh (q*y) : ℝ) : ℂ) * Φ q + ((π/2 * (Real.sinh (q*y) / Real.sinh (π*q*c)) : ℝ) : ℂ) * Plane.ft W q

theorem Rg_cont (c : ℝ) (Φ : ℝ → ℂ) (W : ℝ → ℝ) (q : ℝ) : Continuous (Rg c Φ W q) := by
  unfold Rg
  have h1 : Continuous fun y : ℝ => Real.sinh (q*y) := Real.continuous_sinh.comp (continuous_const.mul continuous_id)
  have h2 : Continuous fun y : ℝ => Real.cosh (q*y) := Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  exact ((Complex.continuous_ofReal.comp (continuous_const.mul (h1.div_const _)).neg).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul h2)).mul continuous_const)).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul (h1.div_const _))).mul continuous_const)

/-- The derivative of R is -(q/π) times the transform of the vertical derivative. -/
theorem Rs_deriv (c : ℝ) (Φ : ℝ → ℂ) (W : ℝ → ℝ) (q y : ℝ) :
    HasDerivAt (Rs c Φ W q) (-((q/π : ℝ) : ℂ) * Rg c Φ W q y) y := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h0 : HasDerivAt (fun y : ℝ => q*y) q y := by simpa using (hasDerivAt_id y).const_mul q
  have h1 := (h0.cosh.div_const (2 * Real.sinh (π*q))).ofReal_comp
  have h2 := ((h0.sinh.div_const 2).ofReal_comp).mul_const (Φ q)
  have h3 := ((h0.cosh.div_const (2 * Real.sinh (π*q*c))).ofReal_comp).mul_const (Plane.ft W q)
  refine ((h1.sub h2).sub h3).congr_deriv ?_
  unfold Rg
  push_cast
  field_simp
  ring

/-- The transform of the vertical derivative at almost every height of the strip. -/
theorem strip_row (μ : Measure Cyl) [IsFiniteMeasure μ] {c a : ℝ} (hc : 0 < c) (hc1 : c < 1) {Φ : ℝ → ℂ}
    (hΦ : Smooth.Decay (π*c) Φ) (hΦc : Continuous Φ) (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ)) {W : ℝ → ℝ} (hW : Integrable W)
    (h : ∀ᵐ p : ℝ × ℝ, |p.2| < π*c → KV μ ((π + (p.2 - a) : ℝ) : Circ) p.1 = Th' p.1 p.2 / 2 +
      π/2 * (Smooth.mulC Φ p.2 p.1).re +
      1/(4*c) * ∫ u, W u * (Real.sin (p.2/c) / (Real.cosh ((p.1-u)/c) + Real.cos (p.2/c)))) {q : ℝ} (hq : q ≠ 0) :
    ∀ᵐ y : ℝ, |y| < π*c → Plane.ft (KV μ ((π + (y - a) : ℝ) : Circ)) q = Rg c Φ W q y := by
  have hπ := Real.pi_pos
  rw [Measure.volume_eq_prod] at h
  have h' := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h)
  filter_upwards [h'] with y hx hy
  simp only [Prod.fst_swap, Prod.snd_swap] at hx
  have hyπ : |y| < π := hy.trans (mul_lt_of_lt_one_right hπ hc1)
  obtain ⟨iT, eT⟩ := Th'_tr hyπ hq
  obtain ⟨iC, eC⟩ := wW_tr hc hy hW hq
  have iF := KV_int μ ((π + (y - a) : ℝ) : Circ)
  have hx' : ∀ᵐ x : ℝ, KV μ ((π + (y - a) : ℝ) : Circ) x = 1/2 * Th' x y + (π/2 * (Smooth.mulC Φ y x).re +
      1/(4*c) * ∫ u, W u * kW c y (x - u)) := by
    filter_upwards [hx] with x h1
    rw [h1 hy]
    unfold kW
    ring
  have iM : Integrable fun x => (Smooth.mulC Φ y x).re := by
    refine (((iF.sub (iT.const_mul (1/2))).sub (iC.const_mul (1/(4*c)))).const_mul (2/π)).congr ?_
    filter_upwards [hx'] with x h1
    simp only [Pi.sub_apply]
    rw [h1]
    field_simp
    ring
  have e1 : Plane.ft (KV μ ((π + (y - a) : ℝ) : Circ)) q = Plane.ft (fun x => 1/2 * Th' x y + (π/2 * (Smooth.mulC Φ y x).re +
      1/(4*c) * ∫ u, W u * kW c y (x - u))) q := by
    refine integral_congr_ae ?_
    filter_upwards [hx'] with x h1
    rw [h1]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have iS : Integrable fun x => π/2 * (Smooth.mulC Φ y x).re + 1/(4*c) * ∫ u, W u * kW c y (x - u) :=
    (iM.const_mul _).add (iC.const_mul _)
  rw [e1, Plane.ft_add (iT.const_mul _) iS, Plane.ft_add (iM.const_mul _) (iC.const_mul _), Plane.ft_smul, Plane.ft_smul,
    Plane.ft_smul, eT, eC, mulC_tr hΦ hΦc hs hy.le iM]
  unfold Rg
  push_cast
  field_simp
  ring

end StripT

/-- (5.27): S on the strip above and below the phase π - a. -/
theorem strip_tr (μ : Measure Cyl) [IsFiniteMeasure μ] {c a : ℝ} (hc : 0 < c) (hc1 : c < 1) {Φ : ℝ → ℂ}
    (hΦ : Smooth.Decay (π*c) Φ) (hΦc : Continuous Φ) (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ)) {W : ℝ → ℝ} (hW : Integrable W)
    (h : ∀ᵐ p : ℝ × ℝ, |p.2| < π*c → KV μ ((π + (p.2 - a) : ℝ) : Circ) p.1 = Th' p.1 p.2 / 2 + π/2 * (Smooth.mulC Φ p.2 p.1).re +
      1/(4*c) * ∫ u, W u * (Real.sin (p.2/c) / (Real.cosh ((p.1-u)/c) + Real.cos (p.2/c))))
    {q : ℝ} (hq : q ≠ 0) {y₁ y₂ : ℝ} (h1 : |y₁| ≤ π*c) (h2 : |y₂| ≤ π*c) :
    SS q (mC μ) ((π + (y₂ - a) : ℝ) : Circ) - SS q (mC μ) ((π + (y₁ - a) : ℝ) : Circ) = Rs c Φ W q y₂ - Rs c Φ W q y₁ := by
  have e1 : ∫ t in (y₁ - a)..(y₂ - a), Plane.ft (KV μ ((π+t : ℝ) : Circ)) q = ∫ y in y₁..y₂, Rg c Φ W q y := by
    rw [← intervalIntegral.integral_comp_sub_right (fun t : ℝ => Plane.ft (KV μ ((π+t : ℝ) : Circ)) q) a]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [strip_row μ hc hc1 hΦ hΦc hs hW h hq, Measure.ae_ne volume (π*c)] with y h3 h4 h5
    refine h3 (abs_lt.2 ?_)
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    rw [mem_uIoc] at h5
    rcases h5 with h5 | h5
    · exact ⟨by linarith, lt_of_le_of_ne (h5.2.trans b2) h4⟩
    · exact ⟨by linarith, lt_of_le_of_ne (h5.2.trans a2) h4⟩
  rw [(SS_KV μ hq _ _).2, e1, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => Rs_deriv c Φ W q y)
    ((continuous_const.mul (Rg_cont c Φ W q)).intervalIntegrable _ _)

#print axioms kV_tr
#print axioms KV_int
#print axioms SS_KV
#print axioms strip_tr
end XXZ.AnnalsGibbs.TBA.Ang
end
