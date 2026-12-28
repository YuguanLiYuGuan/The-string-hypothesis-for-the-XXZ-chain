import AnnalsGibbs.ClaudeTBAPlaneKernel
import AnnalsGibbs.ClaudeTBALemma41
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.AddCircle

/-!
The Fourier multipliers (4.1): on the line ŝ = 1/(2 cosh k) and â_j = e^{-j|k|} for real k, on the
circle ŝ = 1/(2 cosh tk) and â_j = e^{-jt|k|} for integer k.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real FourierTransform

namespace XXZ.AnnalsGibbs.TBA

/-! ### The line -/

/-- ∫ e^{iωx} e^{-|x|} dx = 2/(1+ω²). -/
theorem laplace_transform (ω : ℝ) : Integrable (fun x : ℝ => Complex.exp (ω * x * Complex.I) * Real.exp (-|x|)) ∧
    ∫ x : ℝ, Complex.exp (ω * x * Complex.I) * Real.exp (-|x|) = 2 / (1 + (ω:ℂ)^2) := by
  have e1 : ∀ x ∈ Iic (0:ℝ), Complex.exp (ω * x * Complex.I) * Real.exp (-|x|) =
      Complex.exp ((1 + ω * Complex.I) * x) := fun x hx => by
    rw [abs_of_nonpos hx, neg_neg, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
  have e2 : ∀ x ∈ Ioi (0:ℝ), Complex.exp (ω * x * Complex.I) * Real.exp (-|x|) =
      Complex.exp ((-1 + ω * Complex.I) * x) := fun x hx => by
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have r1 : 0 < (1 + ω * Complex.I).re := by simp
  have r2 : (-1 + ω * Complex.I).re < 0 := by simp
  have i1 : IntegrableOn (fun x : ℝ => Complex.exp (ω * x * Complex.I) * Real.exp (-|x|)) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic r1 0).congr_fun (fun x hx => (e1 x hx).symm) measurableSet_Iic
  have i2 : IntegrableOn (fun x : ℝ => Complex.exp (ω * x * Complex.I) * Real.exp (-|x|)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi r2 0).congr_fun (fun x hx => (e2 x hx).symm) measurableSet_Ioi
  have hu : Iic (0:ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  refine ⟨by rw [← integrableOn_univ, ← hu]; exact i1.union i2, ?_⟩
  rw [← setIntegral_univ, ← hu, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    setIntegral_congr_fun measurableSet_Iic e1, setIntegral_congr_fun measurableSet_Ioi e2,
    integral_exp_mul_complex_Iic r1, integral_exp_mul_complex_Ioi r2]
  have h1 : (1 + ω * Complex.I : ℂ) ≠ 0 := fun h => by rw [h] at r1; simp at r1
  have h2 : (-1 + ω * Complex.I : ℂ) ≠ 0 := fun h => by rw [h] at r2; simp at r2
  have h3 : (1 + (ω:ℂ)^2) = -((1 + ω * Complex.I) * (-1 + ω * Complex.I)) := by
    linear_combination (ω:ℂ)^2 * Complex.I_sq
  rw [h3]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- The transform of the Cauchy density at height one, by Fourier inversion. -/
theorem fourier_aLine_one (k : ℝ) :
    ∫ x : ℝ, Complex.exp (k * x * Complex.I) * aLine 1 x = Real.exp (-|k|) := by
  set f : ℝ → ℂ := fun x => (Real.exp (-|x|) : ℂ) with hf
  have hc : Continuous f := by fun_prop
  have hi : Integrable f := by
    have := (laplace_transform 0).1
    simpa [hf] using this
  have hF : ∀ ξ : ℝ, 𝓕 f ξ = 2 / (1 + ((2 * π * ξ : ℝ):ℂ)^2) := fun ξ => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 := (laplace_transform (-(2 * π * ξ))).2
    rw [show ((-(2 * π * ξ) : ℝ):ℂ)^2 = ((2 * π * ξ : ℝ):ℂ)^2 by push_cast; ring] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, hf]
    congr 2
    push_cast; ring
  have hFi : Integrable (𝓕 f) := by
    have h1 : Integrable fun ξ : ℝ => (1 + (2 * π * ξ)^2)⁻¹ :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * π) ≠ 0)
    have h2 : Integrable fun ξ : ℝ => ((2 * (1 + (2 * π * ξ)^2)⁻¹ : ℝ) : ℂ) := (h1.const_mul 2).ofReal
    refine h2.congr (Eventually.of_forall fun ξ => ?_)
    change ((2 * (1 + (2 * π * ξ)^2)⁻¹ : ℝ) : ℂ) = 𝓕 f ξ
    rw [hF]; push_cast; rw [div_eq_mul_inv]
  have h2 := congrFun (hc.fourierInv_fourier_eq hi hFi) k
  rw [Real.fourierInv_eq'] at h2
  -- substitute x = 2πξ
  have h3 := Measure.integral_comp_mul_left
    (fun x : ℝ => Complex.exp (k * x * Complex.I) * (aLine 1 x : ℂ)) (2 * π)
  have hp := Real.pi_pos
  have h4 : ∫ ξ : ℝ, Complex.exp (k * ((2 * π * ξ : ℝ):ℂ) * Complex.I) * (aLine 1 (2 * π * ξ) : ℂ) =
      ∫ ξ : ℝ, ((2 * π : ℝ) : ℂ)⁻¹ * (Complex.exp (((2 * π * inner ℝ ξ k : ℝ):ℂ) * Complex.I) • 𝓕 f ξ) := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [smul_eq_mul]
    rw [hF]
    have e1 : ((2 * π * inner ℝ ξ k : ℝ):ℂ) = k * ((2 * π * ξ : ℝ):ℂ) := by
      have e0 : inner ℝ ξ k = k * ξ := by rw [RCLike.inner_apply]; simp
      rw [e0]; push_cast; ring
    rw [e1]
    unfold aLine
    have h5 : (1 + ((2 * π * ξ : ℝ):ℂ)^2) ≠ 0 := by
      have : (1 + (2 * π * ξ)^2 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have h6 : (π:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have h7 : (((2 * π * ξ : ℝ):ℂ)^2 + 1) ≠ 0 := by rw [add_comm]; exact h5
    push_cast at h5 h7 ⊢
    field_simp
    ring
  rw [h4, integral_const_mul, h2] at h3
  rw [abs_of_pos (by positivity : 0 < (2 * π)⁻¹)] at h3
  have h8 : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π) ≠ 0)
  have h9 : ∫ x : ℝ, Complex.exp (k * x * Complex.I) * (aLine 1 x : ℂ) = f k := by
    have h10 := congrArg (fun w : ℂ => ((2 * π : ℝ) : ℂ) * w) h3
    simp only [Complex.real_smul] at h10
    push_cast at h10 h8
    rw [mul_inv_cancel_left₀ h8, mul_inv_cancel_left₀ h8] at h10
    exact h10.symm
  exact h9

/-- â_y(k) = e^{-y|k|} on the line. -/
theorem fourier_aLine {y : ℝ} (hy : 0 < y) (k : ℝ) :
    ∫ x : ℝ, Complex.exp (k * x * Complex.I) * aLine y x = Real.exp (-(y * |k|)) := by
  have h1 := Measure.integral_comp_mul_left
    (fun x : ℝ => Complex.exp (k * x * Complex.I) * (aLine y x : ℂ)) y
  have h2 : ∫ u : ℝ, Complex.exp (k * ((y * u : ℝ):ℂ) * Complex.I) * (aLine y (y * u) : ℂ) =
      ∫ u : ℝ, ((y : ℝ) : ℂ)⁻¹ * (Complex.exp (((k * y : ℝ):ℂ) * u * Complex.I) * (aLine 1 u : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have e : aLine y (y * u) = y⁻¹ * aLine 1 u := by
      have h3 : u^2 + 1 ≠ 0 := by positivity
      have h4 : (y * u)^2 + y^2 ≠ 0 := by positivity
      have hp := Real.pi_pos
      unfold aLine
      field_simp
    simp only
    rw [e]
    push_cast
    rw [show (k:ℂ) * (y * u) * Complex.I = k * y * u * Complex.I by ring]
    ring
  rw [h2, integral_const_mul, fourier_aLine_one, abs_of_pos (inv_pos.2 hy), Complex.real_smul] at h1
  have h5 : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h6 := congrArg (fun w : ℂ => (y:ℂ) * w) h1
  push_cast at h6
  rw [mul_inv_cancel_left₀ h5, mul_inv_cancel_left₀ h5] at h6
  rw [← h6, abs_mul, abs_of_pos hy, mul_comm |k|]
  push_cast; rfl

/-- (4.1) on the line: ŝ = 1/(2 cosh k), â_j = e^{-j|k|}, for real k. -/
theorem fourier_line (k : ℝ) :
    ∫ x : ℝ, Complex.exp (k * x * Complex.I) * ((1 / (4 * Real.cosh (π * x / 2)) : ℝ) : ℂ) =
        ((1 / (2 * Real.cosh k) : ℝ) : ℂ) ∧
      ∀ j : ℕ, 1 ≤ j → ∫ x : ℝ, Complex.exp (k * x * Complex.I) *
        ((j / (π * (x ^ 2 + (j:ℝ) ^ 2)) : ℝ) : ℂ) = ((Real.exp (-(j * |k|)) : ℝ) : ℂ) := by
  constructor
  · have h := Plane.fourier_sLine one_pos k
    rw [one_mul] at h
    simp only [sLine_one] at h
    rw [h]; push_cast; rfl
  · intro j hj
    exact fourier_aLine (by exact_mod_cast hj) k

/-! ### The circle -/

/-- The character e^{ikx} on the circle of length 2π. -/
def ek (k : ℤ) (x : Circ) : ℂ := fourier k x

theorem ek_coe (k : ℤ) (x : ℝ) : ek k (x : Circ) = Complex.exp (k * x * Complex.I) := by
  unfold ek
  rw [fourier_coe_apply]
  congr 1
  have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem norm_ek (k : ℤ) (x : Circ) : ‖ek k x‖ = 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    change ‖ek k (x : Circ)‖ = 1
    rw [ek_coe, show (k:ℂ) * x * Complex.I = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

theorem ek_mul (k m : ℤ) (x : Circ) : ek k x * ek m x = ek (k + m) x := by
  unfold ek; rw [fourier_add]

theorem continuous_ek (k : ℤ) : Continuous (ek k) := (fourier k).continuous

theorem integrable_ek (k : ℤ) : Integrable (ek k) :=
  (integrable_const (1:ℝ)).mono' (continuous_ek k).aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_ek k x).le)

theorem integral_ek (k : ℤ) : ∫ x : Circ, ek k x = if k = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have e : (fun x : Circ => ek 0 x) = fun _ => 1 := funext fun x => fourier_zero
    rw [e, integral_const]
    simp [measureReal_def, AddCircle.measure_univ, Real.pi_pos.le]
  · -- translation by π/k changes the sign
    have h1 := integral_add_right_eq_self (μ := (volume : Measure Circ)) (fun x => ek k x)
      ((π / k : ℝ) : Circ)
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast h
    have h2 : ∀ x : Circ, ek k (x + ((π / k : ℝ) : Circ)) = -ek k x := fun x => by
      induction x using QuotientAddGroup.induction_on with
      | H x =>
        change ek k (((x + π / k : ℝ)) : Circ) = -ek k (x : Circ)
        rw [ek_coe, ek_coe]
        have h3 : (k:ℂ) * ((x + π / k : ℝ):ℂ) * Complex.I = k * x * Complex.I + π * Complex.I := by
          have : (k:ℂ) ≠ 0 := by exact_mod_cast h
          push_cast; field_simp
        rw [h3, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    simp only [h2] at h1
    rw [integral_neg] at h1
    exact self_eq_neg.1 h1.symm

/-- (4.1) on the circle: the coefficients of s, by unfolding the periodization. -/
theorem fourier_sCirc {t : ℝ} (ht : 0 < t) (k : ℤ) :
    ∫ x : Circ, ek k x * (sCirc t x : ℂ) = ((1 / (2 * Real.cosh (t * k)) : ℝ) : ℂ) := by
  have hc := continuous_ek k
  have hb := norm_ek k
  have hre : BM fun x : Circ => (ek k x).re :=
    ⟨(Complex.continuous_re.comp hc).measurable, 1, fun x =>
      (Complex.abs_re_le_norm _).trans (hb x).le⟩
  have him : BM fun x : Circ => (ek k x).im :=
    ⟨(Complex.continuous_im.comp hc).measurable, 1, fun x =>
      (Complex.abs_im_le_norm _).trans (hb x).le⟩
  have h1 := integral_periodize (integrable_sLine ht) (continuous_sCirc ht).measurable hre
  have h2 := integral_periodize (integrable_sLine ht) (continuous_sCirc ht).measurable him
  have h3 := Plane.fourier_sLine ht k
  have i1 : Integrable fun x : ℝ => Complex.exp (k * x * Complex.I) * (sLine t x : ℂ) := by
    refine (integrable_sLine ht).ofReal.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [show (k:ℂ) * x * Complex.I = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have i2 : Integrable fun x : Circ => ek k x * (sCirc t x : ℂ) :=
    (integrable_circ (continuous_sCirc ht)).ofReal.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun x => (hb x).le)
  have hC : (((k:ℝ):ℂ)) = (k:ℂ) := by push_cast; rfl
  rw [hC] at h3
  have r1 : (∫ x : Circ, ek k x * (sCirc t x : ℂ)).re = (∫ x : ℝ, Complex.exp (k * x * Complex.I) * (sLine t x : ℂ)).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ i2,
      ← ContinuousLinearMap.integral_comp_comm _ i1]
    refine Eq.trans ?_ (h1.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.reCLM_apply, Complex.re_mul_ofReal]; rfl
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.reCLM_apply, Complex.re_mul_ofReal, ek_coe]
  have r2 : (∫ x : Circ, ek k x * (sCirc t x : ℂ)).im = (∫ x : ℝ, Complex.exp (k * x * Complex.I) * (sLine t x : ℂ)).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ i2,
      ← ContinuousLinearMap.integral_comp_comm _ i1]
    refine Eq.trans ?_ (h2.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.imCLM_apply, Complex.im_mul_ofReal]; rfl
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.imCLM_apply, Complex.im_mul_ofReal, ek_coe]
  rw [Complex.ext r1 r2, h3]
  push_cast; rfl

/-- The Poisson kernel as a Fourier series, a_y = (2π)⁻¹ (1 + Σ_{n≥1} e^{-ny}(e^{inx} + e^{-inx})). -/
theorem hasSum_aCirc {y : ℝ} (hy : 0 < y) (x : Circ) :
    HasSum (fun n : ℕ => ((Real.exp (-y) ^ (n+1) / (2 * π) : ℝ) : ℂ) *
      (ek (n+1:ℕ) x + ek (-(n+1:ℕ)) x)) ((aCirc y x : ℂ) - ((1 / (2 * π) : ℝ) : ℂ)) := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    change HasSum (fun n : ℕ => ((Real.exp (-y) ^ (n+1) / (2 * π) : ℝ) : ℂ) *
      (ek (n+1:ℕ) (x : Circ) + ek (-(n+1:ℕ)) (x : Circ))) ((aPer y x : ℂ) - ((1 / (2 * π) : ℝ) : ℂ))
    simp only [ek_coe]
    have hp := Real.pi_pos
    set r : ℝ := Real.exp (-y) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    set p : ℂ := (r : ℂ) * Complex.exp (x * Complex.I) with hpd
    set q : ℂ := (r : ℂ) * Complex.exp (-(x * Complex.I)) with hqd
    have np : ‖p‖ < 1 := by
      rw [hpd, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]; exact hr1
    have nq : ‖q‖ < 1 := by
      rw [hqd, norm_mul, show -((x:ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1
    have h1 := ((hasSum_geometric_of_norm_lt_one np).mul_left p).add
      ((hasSum_geometric_of_norm_lt_one nq).mul_left q)
    have h2 := h1.mul_left ((1 / (2 * π) : ℝ) : ℂ)
    have e1 : (fun n : ℕ => ((r ^ (n+1) / (2 * π) : ℝ) : ℂ) *
        (Complex.exp (((n+1:ℕ):ℤ) * x * Complex.I) + Complex.exp ((-((n+1:ℕ):ℤ) : ℤ) * x * Complex.I))) =
        fun n : ℕ => ((1 / (2 * π) : ℝ) : ℂ) * (p * p ^ n + q * q ^ n) := funext fun n => by
      rw [← pow_succ', ← pow_succ', hpd, hqd, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      push_cast
      rw [show ((n:ℂ) + 1) * x * Complex.I = (n + 1) * (x * Complex.I) by ring,
        show -((n:ℂ) + 1) * x * Complex.I = (n + 1) * (-(x * Complex.I)) by ring]
      ring
    rw [e1]
    convert h2 using 1
    -- the closed form
    have d1 : (1 - p) ≠ 0 := fun h => by
      rw [← sub_eq_zero.1 h, norm_one] at np; exact lt_irrefl _ np
    have d2 : (1 - q) ≠ 0 := fun h => by
      rw [← sub_eq_zero.1 h, norm_one] at nq; exact lt_irrefl _ nq
    have epq : p * q = (r:ℂ)^2 := by
      rw [hpd, hqd]
      have : Complex.exp (x * Complex.I) * Complex.exp (-(x * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      linear_combination (r:ℂ)^2 * this
    have epq2 : p + q = 2 * r * Complex.cos x := by
      rw [hpd, hqd, Complex.cos]
      rw [show -((x:ℂ) * Complex.I) = -(x:ℂ) * Complex.I by ring]; ring
    have hD : 0 < Real.cosh y - Real.cos x := den_pos hy x
    have eD : (1 - p) * (1 - q) = 2 * r * ((Real.cosh y - Real.cos x : ℝ) : ℂ) := by
      have e2 : (2 * r * Real.cosh y : ℝ) = 1 + r^2 := by
        rw [Real.cosh_eq, hr]
        have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith [this]
      have e3 := congrArg (fun a : ℝ => (a:ℂ)) e2
      push_cast at e3 ⊢
      linear_combination epq - epq2 - e3
    have e4 : p * (1 - p)⁻¹ + q * (1 - q)⁻¹ = (p + q - 2 * (p * q)) / ((1 - p) * (1 - q)) := by
      field_simp; ring
    rw [e4, eD, epq, epq2]
    unfold aPer
    have hr0' : (r:ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hD' : ((Real.cosh y - Real.cos x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have hp' : (π:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have eR := congrArg (fun a : ℝ => (a:ℂ)) (Real.cosh_sub_sinh y)
    rw [← hr] at eR
    push_cast at eR hD' ⊢
    field_simp
    linear_combination (-1 : ℂ) * eR

/-- (4.1) on the circle: the coefficients of a_y are e^{-y|k|}. -/
theorem fourier_aCirc {y : ℝ} (hy : 0 < y) (k : ℤ) :
    ∫ x : Circ, ek k x * (aCirc y x : ℂ) = ((Real.exp (-(y * |(k:ℝ)|)) : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have hp' : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π) ≠ 0)
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-y) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := hr ▸ Real.exp_lt_one_iff.2 (by linarith)
  have hS : ∀ x : Circ, HasSum (fun n : ℕ => ((r ^ (n+1) / (2 * π) : ℝ) : ℂ) *
      (ek (n+1:ℕ) x + ek (-(n+1:ℕ)) x)) ((aCirc y x : ℂ) - ((1 / (2 * π) : ℝ) : ℂ)) := fun x => by
    rw [hr]; exact hasSum_aCirc hy x
  set F : ℕ → Circ → ℂ := fun n x => ((r ^ (n+1) / (2 * π) : ℝ) : ℂ) *
    (ek (k + (n+1:ℕ)) x + ek (k + -(n+1:ℕ)) x) with hF
  have hFi : ∀ n, Integrable (F n) := fun n =>
    ((integrable_ek _).add (integrable_ek _)).const_mul _
  have hFn : ∀ n x, ‖F n x‖ ≤ r ^ n * (1 / π) := fun n x => by
    rw [hF]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖ek (k + (n+1:ℕ)) x + ek (k + -(n+1:ℕ)) x‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_ek, norm_ek]; norm_num)
    calc r ^ (n+1) / (2 * π) * ‖ek (k + (n+1:ℕ)) x + ek (k + -(n+1:ℕ)) x‖
        ≤ r ^ (n+1) / (2 * π) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r ^ (n+1) * (1 / π) := by field_simp
      _ ≤ r ^ n * (1 / π) := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ n)) (by positivity)
  have hFs : Summable fun n => ∫ x, ‖F n x‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_right (∫ _ : Circ, (1 / π)))
    rw [← integral_const_mul]
    exact integral_mono (hFi n).norm (integrable_const _) (hFn n)
  have h1 := hasSum_integral_of_summable_integral_norm hFi hFs
  have h2 : ∀ x : Circ, ∑' n, F n x = ek k x * (aCirc y x : ℂ) - ((1 / (2 * π) : ℝ) : ℂ) * ek k x :=
    fun x => by
      have h3 := ((hS x).mul_left (ek k x)).tsum_eq
      rw [mul_sub, mul_comm (ek k x) ((1 / (2 * π) : ℝ) : ℂ)] at h3
      rw [← h3]
      refine tsum_congr fun n => ?_
      rw [hF]
      simp only
      rw [← ek_mul, ← ek_mul]; ring
  simp only [h2] at h1
  have i2 : Integrable fun x : Circ => ek k x * (aCirc y x : ℂ) :=
    (integrable_circ (continuous_aCirc hy)).ofReal.bdd_mul (c := 1) (continuous_ek k).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_ek k x).le)
  rw [integral_sub i2 ((integrable_ek k).const_mul _), integral_const_mul, integral_ek] at h1
  have h4 : ∀ n, ∫ x, F n x = ((r ^ (n+1) / (2 * π) : ℝ) : ℂ) *
      ((if k + (n+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0) +
        (if k + -(n+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0)) := fun n => by
    rw [hF]
    simp only
    rw [integral_const_mul, integral_add (integrable_ek _) (integrable_ek _), integral_ek, integral_ek]
  simp only [h4] at h1
  have hexp : Real.exp (-(y * |(k:ℝ)|)) = r ^ k.natAbs := by
    have e : |(k:ℝ)| = (k.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e, hr, ← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  by_cases hk : k = 0
  · subst hk
    have h5 : ∀ n : ℕ, ((r ^ (n+1) / (2 * π) : ℝ) : ℂ) *
      ((if (0:ℤ) + (n+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0) +
        (if (0:ℤ) + -(n+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0)) = 0 := fun n => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
    simp only [h5] at h1
    have h6 := h1.unique hasSum_zero
    rw [ite_eq_left trivial] at h6
    rw [sub_eq_zero.1 h6, Int.natAbs_zero, pow_zero, ← Complex.ofReal_mul]
    congr 1
    field_simp
  · obtain ⟨m, hm⟩ : ∃ m, k.natAbs = m + 1 := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hk)
    have h5 : HasSum (fun n : ℕ => ((r ^ (n+1) / (2 * π) : ℝ) : ℂ) *
      ((if k + (n+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0) +
        (if k + -(n+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0))) (((r ^ (m+1) / (2 * π) : ℝ) : ℂ) *
      ((if k + (m+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0) +
        (if k + -(m+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0))) := by
      refine hasSum_single m fun n hn => ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
    have h6 := h1.unique h5
    rw [ite_eq_right hk, mul_zero, sub_zero] at h6
    rw [h6, hm]
    have h7 : ((if k + (m+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0) +
        (if k + -(m+1:ℕ) = 0 then ((2 * π : ℝ) : ℂ) else 0)) = ((2 * π : ℝ) : ℂ) := by
      rcases Int.natAbs_eq k with h | h
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
    rw [h7, ← Complex.ofReal_mul]
    congr 1
    field_simp

/-- (4.1) on the circle: ŝ = 1/(2 cosh tk), â_j = e^{-jt|k|}, for integer k. -/
theorem fourier_circle {t : ℝ} (ht : 0 < t) (k : ℤ) :
    ∫ x : Circ, ek k x * (sCirc t x : ℂ) = ((1 / (2 * Real.cosh (t * k)) : ℝ) : ℂ) ∧
      ∀ j : ℕ, 1 ≤ j → ∫ x : Circ, ek k x * (aCirc (j * t) x : ℂ) =
        ((Real.exp (-(j * t * |(k:ℝ)|)) : ℝ) : ℂ) :=
  ⟨fourier_sCirc ht k, fun j hj => fourier_aCirc (mul_pos (by exact_mod_cast hj) ht) k⟩

#print axioms fourier_circle
#print axioms hasSum_aCirc
#print axioms fourier_line
#print axioms integral_ek
#print axioms fourier_sCirc
end XXZ.AnnalsGibbs.TBA
end
