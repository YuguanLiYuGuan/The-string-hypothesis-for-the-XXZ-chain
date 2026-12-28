import AnnalsGibbs.ClaudeTBARootsC

/-!
Differences of the logarithmic potential in the direction of the circle.  For a finite measure m on
Circ × ℝ let 𝒟(θ,x) = V(θ-a,x) - V(θ+a,x), where V is its potential for the kernel
log |sin((θ+ix)/2)|.  The difference of the kernel is integrable on Circ × ℝ, and the double transform
of 𝒟 is -4πi sin(na)/(n²+q²) times that of m.  This is the form of the potentials needed for Δ < 1,
where the rapidities x + iθ have a periodic imaginary part.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim

/-! ### Convolution of an integrable function with a finite measure -/

section Gen
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {l : Measure G} [SFinite l] [l.IsAddLeftInvariant]

theorem conv_prod {E : G → ℝ} (hE : Measurable E) (hi : Integrable E l) (m : Measure G) [IsFiniteMeasure m] :
    Integrable (fun z : G × G => E (z.1 - z.2)) (l.prod m) := by
  have hm : Measurable fun z : G × G => E (z.1 - z.2) := hE.comp (measurable_fst.sub measurable_snd)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun y => hi.comp_sub_right y, ?_⟩
  have e : (fun y => ∫ x, ‖E (x - y)‖ ∂l) = fun _ => ∫ x, ‖E x‖ ∂l := by
    funext y
    exact integral_sub_right_eq_self (fun x => ‖E x‖) y
  rw [e]
  exact integrable_const _

/-- The transform of E * m for a unitary character. -/
theorem conv_char {E : G → ℝ} (hE : Measurable E) (hi : Integrable E l) (m : Measure G) [IsFiniteMeasure m]
    {χ : G → ℂ} (hχ : Continuous χ) (hn : ∀ p, ‖χ p‖ = 1) (ha : ∀ p q, χ (p + q) = χ p * χ q) :
    Integrable (fun p => ∫ q, E (p - q) ∂m) l ∧
    ∫ p, χ p * ((∫ q, E (p - q) ∂m : ℝ) : ℂ) ∂l = (∫ p, χ p * (E p : ℂ) ∂l) * ∫ q, χ q ∂m := by
  have h1 := conv_prod hE hi m
  refine ⟨h1.integral_prod_left, ?_⟩
  have h2 : Integrable (fun z : G × G => χ z.1 * (E (z.1 - z.2) : ℂ)) (l.prod m) :=
    h1.ofReal.bdd_mul (c := 1) (hχ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => (hn z.1).le)
  have e1 : ∀ p, χ p * ((∫ q, E (p - q) ∂m : ℝ) : ℂ) = ∫ q, χ p * (E (p - q) : ℂ) ∂m := by
    intro p
    rw [integral_const_mul, integral_complex_ofReal]
  rw [integral_congr_ae (Eventually.of_forall e1), integral_integral_swap h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  beta_reduce
  have e2 : ∀ p, χ p * (E (p - q) : ℂ) = χ q * (χ (p - q) * (E (p - q) : ℂ)) := by
    intro p
    have h3 := ha q (p - q)
    rw [add_sub_cancel] at h3
    rw [h3]; ring
  rw [integral_congr_ae (Eventually.of_forall e2), integral_const_mul,
    integral_sub_right_eq_self (fun p => χ p * (E p : ℂ)) q, mul_comm]

end Gen

/-! ### The kernel without its linear part -/

/-- log |1 - e^{-|x|+iθ}|. -/
def ell (θ : Circ) (x : ℝ) : ℝ := UCirc θ x - (|x| / 2 - Real.log 2)

theorem ell_even (θ : Circ) (x : ℝ) : ell θ |x| = ell θ x := by
  unfold ell; rw [UCirc_abs, abs_abs]

theorem ell_meas : Measurable fun p : Circ × ℝ => ell p.1 p.2 := by
  unfold ell
  have h : Measurable fun p : Circ × ℝ => |p.2| / 2 - Real.log 2 := by fun_prop
  exact meas_UCirc₂.sub h

theorem ell_eq (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    ell (θ : Circ) x = Real.log (1 - 2 * Real.exp (-x) * Real.cos θ + Real.exp (-x)^2) / 2 := by
  have h0 := Real.exp_pos (-x)
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hc := Real.cos_le_one θ
  have h3 : 0 < 1 - 2 * Real.exp (-x) * Real.cos θ + Real.exp (-x)^2 := by nlinarith
  have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h5 : (Real.cosh x - Real.cos θ) / 2 =
      Real.exp x * (1 - 2 * Real.exp (-x) * Real.cos θ + Real.exp (-x)^2) / 4 := by
    rw [Real.cosh_eq]
    linear_combination (Real.cos θ / 2 - Real.exp (-x) / 4) * h4
  unfold ell
  rw [UCirc_coe, USin_eq, h5, Real.log_div (mul_pos (Real.exp_pos x) h3).ne' (by norm_num),
    Real.log_mul (Real.exp_pos x).ne' h3.ne', Real.log_exp, abs_of_pos hx,
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast; ring

theorem ell_le (θ : Circ) {x : ℝ} (hx : 0 < x) : ell θ x ≤ Real.exp (-x) := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change ell (θ : Circ) x ≤ _
  have h0 := Real.exp_pos (-x)
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hc := Real.neg_one_le_cos θ
  have hc' := Real.cos_le_one θ
  have h3 : 0 < 1 - 2 * Real.exp (-x) * Real.cos θ + Real.exp (-x)^2 := by nlinarith
  rw [ell_eq θ hx]
  have h4 : Real.log (1 - 2 * Real.exp (-x) * Real.cos θ + Real.exp (-x)^2) ≤ Real.log ((1 + Real.exp (-x))^2) :=
    Real.log_le_log h3 (by nlinarith)
  rw [Real.log_pow] at h4
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by linarith)
  push_cast at h4
  linarith

theorem ell_ge (θ : Circ) {x : ℝ} (hx : 0 < x) : Real.log (1 - Real.exp (-x)) ≤ ell θ x := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change _ ≤ ell (θ : Circ) x
  have h0 := Real.exp_pos (-x)
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hc' := Real.cos_le_one θ
  rw [ell_eq θ hx]
  have h4 : Real.log ((1 - Real.exp (-x))^2) ≤ Real.log (1 - 2 * Real.exp (-x) * Real.cos θ + Real.exp (-x)^2) :=
    Real.log_le_log (by have : 0 < 1 - Real.exp (-x) := by linarith
                        positivity) (by nlinarith)
  rw [Real.log_pow] at h4
  push_cast at h4
  linarith

theorem ell_int {x : ℝ} (hx : 0 < x) : Integrable fun θ : Circ => ell θ x := by
  refine (integrable_const (Real.exp (-x) + |Real.log (1 - Real.exp (-x))|)).mono'
    (ell_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
  have h1 := ell_le θ hx
  have h2 := ell_ge θ hx
  have h3 := neg_abs_le (Real.log (1 - Real.exp (-x)))
  have h4 := Real.exp_pos (-x)
  have h5 := abs_nonneg (Real.log (1 - Real.exp (-x)))
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The coefficients of log |1 - e^{-r+iθ}| for two values of r. -/
theorem ell_tr_sub (k : ℤ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    ∫ θ : Circ, ek k θ * (ell θ r : ℂ) = (∫ θ : Circ, ek k θ * (ell θ r' : ℂ)) +
      (((π * (Fr |(k:ℝ)| r - Fr |(k:ℝ)| r') : ℝ) : ℂ) - ((r - r') / 2 : ℝ) * ∫ θ : Circ, ek k θ) := by
  have h2 : (1:ℝ) < 2 := by norm_num
  obtain ⟨a1, a2⟩ := Heights.D_tr (circJoint h2) hr hr'
  have a3 : ∫ θ : Circ, ek k θ * ((UCirc θ r - UCirc θ r' : ℝ) : ℂ) = ((π * (Fr |(k:ℝ)| r - Fr |(k:ℝ)| r') : ℝ) : ℂ) := a2 k
  have b : ∀ {f : Circ → ℝ}, Integrable f → Integrable fun θ => ek k θ * (f θ : ℂ) := fun hf =>
    circChars.int hf k
  have e : ∀ θ : Circ, ek k θ * (ell θ r : ℂ) = ek k θ * (ell θ r' : ℂ) +
      (ek k θ * ((UCirc θ r - UCirc θ r' : ℝ) : ℂ) - (((r - r') / 2 : ℝ) : ℂ) * ek k θ) := by
    intro θ
    unfold ell
    rw [abs_of_pos hr, abs_of_pos hr']
    push_cast; ring
  have i1 : Integrable fun θ : Circ => ek k θ * ((UCirc θ r - UCirc θ r' : ℝ) : ℂ) := b a1
  have i2 : Integrable fun θ : Circ => (((r - r') / 2 : ℝ) : ℂ) * ek k θ := (integrable_ek k).const_mul _
  have i3 : Integrable fun θ : Circ => ek k θ * ((UCirc θ r - UCirc θ r' : ℝ) : ℂ) - (((r - r') / 2 : ℝ) : ℂ) * ek k θ :=
    i1.sub i2
  rw [integral_congr_ae (Eventually.of_forall e), integral_add (b (ell_int hr')) i3, integral_sub i1 i2, a3,
    integral_const_mul]

theorem ell_tendsto (k : ℤ) : Tendsto (fun r : ℝ => ∫ θ : Circ, ek k θ * (ell θ r : ℂ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => Real.exp (-r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h2 : Tendsto (fun r : ℝ => |Real.log (1 - Real.exp (-r))|) atTop (𝓝 0) := by
    have h3 : Tendsto (fun r : ℝ => 1 - Real.exp (-r)) atTop (𝓝 1) := by simpa using h1.const_sub 1
    have h4 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h3).abs
    simpa using h4
  have h5 : Tendsto (fun r : ℝ => (Real.exp (-r) + |Real.log (1 - Real.exp (-r))|) * (volume : Measure Circ).real univ)
      atTop (𝓝 0) := by simpa using (h1.add h2).mul_const ((volume : Measure Circ).real univ)
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun θ => ?_)
  have h6 := ell_le θ hr
  have h7 := ell_ge θ hr
  have h8 := neg_abs_le (Real.log (1 - Real.exp (-r)))
  have h9 := Real.exp_pos (-r)
  have h10 := abs_nonneg (Real.log (1 - Real.exp (-r)))
  rw [norm_mul, norm_ek, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The mean over the circle vanishes. -/
theorem ell_mean {r : ℝ} (hr : 0 < r) : ∫ θ : Circ, ell θ r = 0 := by
  have h1 : ∀ r' : ℝ, 0 < r' → ∫ θ : Circ, ek 0 θ * (ell θ r : ℂ) = ∫ θ : Circ, ek 0 θ * (ell θ r' : ℂ) := by
    intro r' hr'
    rw [ell_tr_sub 0 hr hr', integral_ek, ite_eq_left rfl]
    have e : ∀ s : ℝ, Fr |((0:ℤ):ℝ)| s = s := fun s => by simp [Fr]
    rw [e, e]
    push_cast; ring
  have h2 := (ell_tendsto 0).congr' (((eventually_gt_atTop (0:ℝ)).mono fun r' hr' => (h1 r' hr').symm))
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  have e : ∀ θ : Circ, ek 0 θ * (ell θ r : ℂ) = (ell θ r : ℂ) := fun θ => by
    have : ek 0 θ = 1 := circChars.c_zero θ
    rw [this, one_mul]
  rw [integral_congr_ae (Eventually.of_forall e), integral_complex_ofReal] at h3
  exact_mod_cast h3.symm

/-- The coefficients for k ≠ 0. -/
theorem ell_tr {k : ℤ} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∫ θ : Circ, ek k θ * (ell θ r : ℂ) = ((-(π / |(k:ℝ)|) * Real.exp (-(|(k:ℝ)| * r)) : ℝ) : ℂ) := by
  have hk' : 0 < |(k:ℝ)| := abs_pos.2 (by exact_mod_cast hk)
  have h1 : ∀ r' : ℝ, 0 < r' → ∫ θ : Circ, ek k θ * (ell θ r : ℂ) = (∫ θ : Circ, ek k θ * (ell θ r' : ℂ)) +
      ((-(π / |(k:ℝ)|) * Real.exp (-(|(k:ℝ)| * r)) + (π / |(k:ℝ)|) * Real.exp (-(|(k:ℝ)| * r')) : ℝ) : ℂ) := by
    intro r' hr'
    rw [ell_tr_sub k hr hr', integral_ek, ite_eq_right hk, mul_zero, sub_zero, Fr_pos hk', Fr_pos hk']
    congr 2; field_simp; ring
  have h2 : Tendsto (fun r' : ℝ => Real.exp (-(|(k:ℝ)| * r'))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk'))
  have h3 : Tendsto (fun r' : ℝ => ((-(π / |(k:ℝ)|) * Real.exp (-(|(k:ℝ)| * r)) +
      (π / |(k:ℝ)|) * Real.exp (-(|(k:ℝ)| * r')) : ℝ) : ℂ)) atTop
      (𝓝 ((-(π / |(k:ℝ)|) * Real.exp (-(|(k:ℝ)| * r)) + (π / |(k:ℝ)|) * 0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((h2.const_mul _).const_add _)
  have h4 := ((ell_tendsto k).add h3).congr' ((eventually_gt_atTop (0:ℝ)).mono fun r' hr' => (h1 r' hr').symm)
  have h5 := tendsto_nhds_unique tendsto_const_nhds h4
  rw [h5]; push_cast; ring

/-- ∫ |log |1 - e^{-r+iθ}|| dθ ≤ 4π e^{-r}, since the mean vanishes. -/
theorem ell_abs {r : ℝ} (hr : 0 < r) : ∫ θ : Circ, |ell θ r| ≤ 4 * π * Real.exp (-r) := by
  have h1 : ∀ θ : Circ, |ell θ r| ≤ 2 * Real.exp (-r) - ell θ r := by
    intro θ
    have h2 := ell_le θ hr
    have h3 := Real.exp_pos (-r)
    rw [abs_le]; constructor <;> linarith
  have hi := (integrable_const (μ := (volume : Measure Circ)) (2 * Real.exp (-r)))
  refine (integral_mono (ell_int hr).abs (hi.sub (ell_int hr)) h1).trans (le_of_eq ?_)
  have e := integral_sub hi (ell_int hr)
  refine e.trans ?_
  rw [ell_mean hr, integral_const, sub_zero, smul_eq_mul]
  have h4 : (volume : Measure Circ).real univ = 2 * π := by
    rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal (by positivity)]
  rw [h4]; ring

theorem ell_prod : Integrable (fun p : Circ × ℝ => ell p.1 p.2) ((volume : Measure Circ).prod volume) := by
  rw [integrable_prod_iff' ell_meas.aestronglyMeasurable]
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have e : ∀ x : ℝ, (fun θ : Circ => ell θ x) = fun θ => ell θ |x| := fun x => by
    funext θ; rw [ell_even]
  constructor
  · filter_upwards [h0] with x hx
    change Integrable fun θ : Circ => ell θ x
    rw [e]; exact ell_int (abs_pos.2 hx)
  · have h1 : Integrable fun x : ℝ => 4 * π * Real.exp (-|x|) := by
      have h2 := (laplace_shift one_pos 0 0).1.norm
      refine (h2.const_mul (4 * π)).congr (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp
    refine h1.mono' ?_ ?_
    · exact (ell_meas.norm.aestronglyMeasurable (μ := (volume : Measure Circ).prod (volume : Measure ℝ))).prod_swap.integral_prod_right'
    · filter_upwards [h0] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have h3 := ell_abs (abs_pos.2 hx)
      have h4 : (fun θ : Circ => ‖ell θ x‖) = fun θ => |ell θ (|x|)| := by
        funext θ; rw [ell_even, Real.norm_eq_abs]
      change ∫ θ : Circ, ‖ell θ x‖ ≤ _
      rw [h4]; exact h3

/-! ### Differences in the angle -/

/-- The kernel of V(θ-a,x) - V(θ+a,x). -/
def Ea (a : ℝ) (p : Circ × ℝ) : ℝ := ell (p.1 - (a : Circ)) p.2 - ell (p.1 + (a : Circ)) p.2

theorem Ea_meas (a : ℝ) : Measurable (Ea a) := by
  have h1 : Measurable fun p : Circ × ℝ => (p.1 - (a : Circ), p.2) := by fun_prop
  have h2 : Measurable fun p : Circ × ℝ => (p.1 + (a : Circ), p.2) := by fun_prop
  exact (ell_meas.comp h1).sub (ell_meas.comp h2)

theorem ell_shift (a : Circ) : Integrable (fun p : Circ × ℝ => ell (p.1 + a) p.2) ((volume : Measure Circ).prod volume) :=
  ((measurePreserving_add_right (volume : Measure Circ) a).prod (MeasurePreserving.id (volume : Measure ℝ))).integrable_comp_of_integrable
    ell_prod

theorem Ea_int (a : ℝ) : Integrable (Ea a) ((volume : Measure Circ).prod volume) := by
  have h1 := ell_shift (-(a : Circ))
  simp only [← sub_eq_add_neg] at h1
  exact h1.sub (ell_shift (a : Circ))

theorem ek_neg_coe (n : ℤ) (a : ℝ) : ek n (a : Circ) - ek n (-(a : Circ)) = 2 * Real.sin (n * a) * Complex.I := by
  rw [← AddCircle.coe_neg, ek_coe, ek_coe]
  have h1 : Complex.exp (n * a * Complex.I) = Complex.cos (n * a) + Complex.sin (n * a) * Complex.I := Complex.exp_mul_I _
  have h2 : Complex.exp (n * ((-a : ℝ) : ℂ) * Complex.I) = Complex.cos (n * a) - Complex.sin (n * a) * Complex.I := by
    rw [show (n:ℂ) * ((-a : ℝ) : ℂ) * Complex.I = (-(n * a)) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]; ring
  rw [h1, h2]; push_cast; ring

/-- The double transform of the kernel for n ≠ 0. -/
theorem Ea_tr {n : ℤ} (hn : n ≠ 0) (q a : ℝ) :
    ∫ p, circChars.wave n q p * (Ea a p : ℂ) ∂((volume : Measure Circ).prod (volume : Measure ℝ)) =
      -(4 * π * Real.sin (n * a) / ((n:ℝ)^2 + q^2) : ℝ) * Complex.I := by
  have hn' : 0 < |(n:ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have hi : Integrable (fun p => circChars.wave n q p * (Ea a p : ℂ)) ((volume : Measure Circ).prod (volume : Measure ℝ)) :=
    (Ea_int a).ofReal.bdd_mul (c := 1) (circChars.continuous_wave n q).aestronglyMeasurable
      (Eventually.of_forall fun p => (circChars.norm_wave n q p).le)
  rw [integral_prod_symm _ hi]
  have h1 : ∀ᵐ x : ℝ, ∫ θ : Circ, circChars.wave n q (θ, x) * (Ea a (θ, x) : ℂ) =
      (2 * Real.sin (n * a) * Complex.I * ((-(π / |(n:ℝ)|) : ℝ) : ℂ)) *
        (Complex.exp (q * x * Complex.I) * (Real.exp (-(|(n:ℝ)| * |x - 0|)) : ℂ)) := by
    filter_upwards [h0] with x hx
    have hx' := abs_pos.2 hx
    have hs : ∀ b : Circ, Integrable (fun θ : Circ => ek n θ * (ell (θ + b) x : ℂ)) ∧
        ∫ θ : Circ, ek n θ * (ell (θ + b) x : ℂ) = ek n (-b) * ∫ θ : Circ, ek n θ * (ell θ x : ℂ) := by
      intro b
      have e : ∀ θ : Circ, ek n θ * (ell (θ + b) x : ℂ) = ek n (-b) * (ek n (θ + b) * (ell (θ + b) x : ℂ)) := by
        intro θ
        have h3 := circChars.add n (θ + b) (-b)
        rw [add_neg_cancel_right] at h3
        have h4 : ek n θ = ek n (θ + b) * ek n (-b) := h3
        rw [h4]; ring
      have h5 : Integrable (fun θ : Circ => ek n θ * (ell θ x : ℂ)) := by
        have h6 := circChars.int (ell_int hx') n
        refine h6.congr (Eventually.of_forall fun θ => ?_)
        beta_reduce
        rw [ell_even]; rfl
      constructor
      · exact ((h5.comp_add_right b).const_mul (ek n (-b))).congr (Eventually.of_forall fun θ => (e θ).symm)
      · rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul,
          integral_add_right_eq_self (fun θ : Circ => ek n θ * (ell θ x : ℂ)) b]
    obtain ⟨a1, a2⟩ := hs (-(a : Circ))
    obtain ⟨b1, b2⟩ := hs (a : Circ)
    have e2 : ∫ θ : Circ, ek n θ * (ell θ x : ℂ) = ((-(π / |(n:ℝ)|) * Real.exp (-(|(n:ℝ)| * |x|)) : ℝ) : ℂ) := by
      rw [← ell_tr hn hx']
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce; rw [ell_even]
    have e3 : ∀ θ : Circ, circChars.wave n q (θ, x) * (Ea a (θ, x) : ℂ) = Complex.exp (q * x * Complex.I) *
        (ek n θ * (ell (θ + -(a : Circ)) x : ℂ) - ek n θ * (ell (θ + (a : Circ)) x : ℂ)) := by
      intro θ
      change ek n θ * Complex.exp (q * x * Complex.I) * ((ell (θ - (a : Circ)) x - ell (θ + (a : Circ)) x : ℝ) : ℂ) = _
      rw [sub_eq_add_neg θ]
      push_cast; ring
    rw [integral_congr_ae (Eventually.of_forall e3), integral_const_mul, integral_sub a1 b1, a2, b2, neg_neg, ← sub_mul,
      ek_neg_coe, e2, sub_zero]
    push_cast; ring
  rw [integral_congr_ae h1, integral_const_mul, (laplace_shift hn' q 0).2, sq_abs]
  have hD : ((n:ℝ)^2 + q^2 : ℝ) ≠ 0 := by
    have : 0 < (n:ℝ)^2 := by rw [← sq_abs]; positivity
    positivity
  have e4 : (2 * Real.sin (n * a) * (-(π / |(n:ℝ)|)) * (2 * |(n:ℝ)| / ((n:ℝ)^2 + q^2)) : ℝ) =
      -(4 * π * Real.sin (n * a) / ((n:ℝ)^2 + q^2)) := by
    field_simp; ring
  have e5 := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) e4
  beta_reduce at e5
  push_cast at e5 ⊢
  rw [← e5]
  simp only [mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_zero]
  ring

/-- 𝒟(θ,x) = ∫ [log |sin((θ-a-θ'+i(x-x'))/2)| - log |sin((θ+a-θ'+i(x-x'))/2)|] dm(θ',x'). -/
def DD (a : ℝ) (m : Measure (Circ × ℝ)) (p : Circ × ℝ) : ℝ := ∫ q, Ea a (p - q) ∂m

theorem wave_add (n : ℤ) (q : ℝ) (p r : Circ × ℝ) :
    circChars.wave n q (p + r) = circChars.wave n q p * circChars.wave n q r := by
  have h1 : ek n (p.1 + r.1) = ek n p.1 * ek n r.1 := circChars.add n p.1 r.1
  change ek n (p.1 + r.1) * Complex.exp (q * ((p.2 + r.2 : ℝ) : ℂ) * Complex.I) =
    ek n p.1 * Complex.exp (q * p.2 * Complex.I) * (ek n r.1 * Complex.exp (q * r.2 * Complex.I))
  rw [h1, show (q * ((p.2 + r.2 : ℝ) : ℂ) * Complex.I) = q * p.2 * Complex.I + q * r.2 * Complex.I by push_cast; ring,
    Complex.exp_add]
  ring

/-- 𝒟 is integrable on Circ × ℝ, and its double transform is -4πi sin(na)/(n²+q²) times that of m, n ≠ 0. -/
theorem DD_tr (a : ℝ) (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] :
    Integrable (DD a m) ((volume : Measure Circ).prod volume) ∧ ∀ n : ℤ, n ≠ 0 → ∀ q : ℝ,
    ∫ p, circChars.wave n q p * (DD a m p : ℂ) ∂((volume : Measure Circ).prod (volume : Measure ℝ)) =
      -(4 * π * Real.sin (n * a) / ((n:ℝ)^2 + q^2) : ℝ) * Complex.I * ∫ p, circChars.wave n q p ∂m := by
  refine ⟨(conv_char (Ea_meas a) (Ea_int a) m continuous_const (χ := fun _ => 1) (by simp) (by simp)).1, fun n hn q => ?_⟩
  rw [← Ea_tr hn q a]
  exact (conv_char (Ea_meas a) (Ea_int a) m (circChars.continuous_wave n q) (circChars.norm_wave n q) (wave_add n q)).2

theorem kerCyl_sm : Measurable fun z : (Circ × ℝ) × (Circ × ℝ) => kerCyl z.1.1 z.1.2 (Sum.inl z.2) := by
  have h1 : Measurable fun z : (Circ × ℝ) × (Circ × ℝ) => z.1 - z.2 := measurable_fst.sub measurable_snd
  have h2 : Measurable fun z : (Circ × ℝ) × (Circ × ℝ) => |z.2.2| / 2 - Real.log 2 := by fun_prop
  exact (meas_UCirc₂.comp h1).sub h2

/-- At almost every point the difference of the potential at the angles θ ∓ a is 𝒟; the two ends cancel. -/
theorem VC_diff (μ : Measure Cyl) [IsFiniteMeasure μ] (a : ℝ) :
    ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)),
      VC μ (p.1 - (a : Circ)) p.2 - VC μ (p.1 + (a : Circ)) p.2 = DD a (mC μ) p := by
  have hs : ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)),
      Integrable (fun q => kerCyl p.1 p.2 (Sum.inl q)) (mC μ) := by
    have h1 : MeasurableSet {p : Circ × ℝ | Integrable (fun q => kerCyl p.1 p.2 (Sum.inl q)) (mC μ)} :=
      measurableSet_integrable (f := fun (p : Circ × ℝ) (q : Circ × ℝ) => kerCyl p.1 p.2 (Sum.inl q))
        kerCyl_sm.stronglyMeasurable
    have h2 : ∀ᵐ z : ℝ × Circ ∂((volume : Measure ℝ).prod (volume : Measure Circ)),
        Integrable (fun q => kerCyl z.2 z.1 (Sum.inl q)) (mC μ) := by
      refine (Measure.ae_prod_iff_ae_ae (measurable_swap h1)).2 ?_
      filter_upwards [Heights.ae_height (mC μ)] with x hx
      exact circ_ae_int (mC μ) hx
    have h3 := (Measure.measurePreserving_swap (μ := (volume : Measure Circ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h2
    exact h3
  have hq : ∀ b : Circ, ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)),
      Integrable (fun q => kerCyl (p.1 + b) p.2 (Sum.inl q)) (mC μ) := fun b =>
    ((measurePreserving_add_right (volume : Measure Circ) b).prod
      (MeasurePreserving.id (volume : Measure ℝ))).quasiMeasurePreserving.ae hs
  filter_upwards [hq (-(a : Circ)), hq (a : Circ)] with p a1 a2
  rw [← sub_eq_add_neg] at a1
  unfold VC
  rw [(cyl_integral a1).2, (cyl_integral a2).2]
  have e : ∀ q : Circ × ℝ, kerCyl (p.1 - (a : Circ)) p.2 (Sum.inl q) - kerCyl (p.1 + (a : Circ)) p.2 (Sum.inl q) = Ea a (p - q) := by
    intro q
    change (UCirc (p.1 - (a : Circ) - q.1) (p.2 - q.2) - (|q.2| / 2 - Real.log 2)) -
      (UCirc (p.1 + (a : Circ) - q.1) (p.2 - q.2) - (|q.2| / 2 - Real.log 2)) =
      (UCirc (p.1 - q.1 - (a : Circ)) (p.2 - q.2) - (|p.2 - q.2| / 2 - Real.log 2)) -
      (UCirc (p.1 - q.1 + (a : Circ)) (p.2 - q.2) - (|p.2 - q.2| / 2 - Real.log 2))
    rw [show p.1 - (a : Circ) - q.1 = p.1 - q.1 - (a : Circ) by abel, show p.1 + (a : Circ) - q.1 = p.1 - q.1 + (a : Circ) by abel]
    ring
  have h4 := integral_sub a1 a2
  rw [integral_congr_ae (Eventually.of_forall e)] at h4
  change _ = ∫ q, Ea a (p - q) ∂(mC μ)
  rw [h4]
  simp only [kerCyl]
  ring

#print axioms conv_char
#print axioms ell_tr
#print axioms ell_prod
#print axioms DD_tr
#print axioms VC_diff
end XXZ.AnnalsGibbs.TBA.Ang
end
