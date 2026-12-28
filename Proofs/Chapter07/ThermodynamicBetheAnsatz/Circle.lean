import AnnalsGibbs.ClaudeTBALine
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
The kernels on the circle ℝ / 2πℤ with its length measure.

  a_y(x) = sinh y / (2π (cosh y - cos x)),   s = Σ_n s_t(x + 2π n).

Integrals against a_y become integrals against the Cauchy density under
u = 2 arctan(tanh(y/2) v).  This gives the mass, and the limit y ↓ 0 by
dominated convergence.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

instance twoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The circle ℝ / 2πℤ. -/
abbrev Circ := AddCircle (2 * π)

section Periodization

theorem periodic_tsum (f : ℝ → ℝ) :
    Function.Periodic (fun x => ∑' n : ℤ, f (x + n * (2 * π))) (2 * π) := by
  intro x
  have h := (Equiv.addRight (1:ℤ)).tsum_eq fun n : ℤ => f (x + n * (2 * π))
  simp only [Equiv.coe_addRight] at h
  change ∑' n : ℤ, f (x + 2 * π + n * (2 * π)) = ∑' n : ℤ, f (x + n * (2 * π))
  rw [← h]
  refine tsum_congr fun n => ?_
  congr 1
  push_cast
  ring

/-- The periodization of a function on the line. -/
def periodize (f : ℝ → ℝ) : Circ → ℝ := (periodic_tsum f).lift

theorem periodize_coe (f : ℝ → ℝ) (x : ℝ) :
    periodize f (x : Circ) = ∑' n : ℤ, f (x + n * (2 * π)) := rfl

/-- The integers as the group of deck translations. -/
def shiftEquiv : ℤ ≃ (AddSubgroup.zmultiples (2 * π)).op :=
  Equiv.ofBijective (fun n => ⟨AddOpposite.op (n • (2 * π)), by
    rw [AddSubgroup.mem_op, AddOpposite.unop_op]
    exact AddSubgroup.zsmul_mem_zmultiples _ n⟩) ⟨by
    intro m n h
    have h1 : m • (2 * π) = n • (2 * π) := congrArg
      (fun p : (AddSubgroup.zmultiples (2 * π)).op => AddOpposite.unop p.1) h
    rw [zsmul_eq_mul, zsmul_eq_mul] at h1
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h1, by
    rintro ⟨p, hp⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (AddSubgroup.mem_op.1 hp)
    exact ⟨n, Subtype.ext (AddOpposite.unop_injective hn)⟩⟩

theorem periodize_eq (f : ℝ → ℝ) :
    periodize f = QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples (2 * π)) f := by
  funext u
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change ∑' n : ℤ, f (x + n * (2 * π)) =
      ∑' a : (AddSubgroup.zmultiples (2 * π)).op, f (a +ᵥ x)
    rw [← shiftEquiv.tsum_eq]
    refine tsum_congr fun n => ?_
    change _ = f (x + n • (2 * π))
    rw [zsmul_eq_mul]

/-- Integration over the circle against a periodization is integration over the
line.  The measure on the circle has total mass 2π. -/
theorem integral_periodize {f : ℝ → ℝ} (hf : Integrable f) (hm : Measurable (periodize f))
    {F : Circ → ℝ} (hF : BM F) :
    ∫ u : Circ, F u * periodize f u = ∫ x : ℝ, F (x : Circ) * f x := by
  have hd := isAddFundamentalDomain_Ioc' (T := 2 * π) Real.two_pi_pos 0
  have hmap : Measure.map (@QuotientAddGroup.mk ℝ _ (AddSubgroup.zmultiples (2 * π)))
      (volume.restrict (Ioc 0 (0 + 2 * π))) = (volume : Measure Circ) :=
    (AddCircle.measurePreserving_mk (2 * π) 0).map_eq
  obtain ⟨M, hM⟩ := hF.bdd
  have h := QuotientAddGroup.integral_mul_eq_integral_automorphize_mul hd hf (g := F)
    (by rw [hmap]; exact hF.meas.aestronglyMeasurable)
    (by
      rw [hmap]
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun u => ?_)
      change ‖F u‖ₑ ≤ _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM u))
    (by rw [hmap, ← periodize_eq]; exact hm.aestronglyMeasurable)
  rw [hmap, ← periodize_eq] at h
  exact h.symm

theorem summable_exp_int {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℤ => Real.exp (-(r * |(n:ℝ)|)) := by
  have h : Summable fun n : ℕ => Real.exp (-(r * n)) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-r)).le
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hr))).congr fun n => ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa only [Int.cast_natCast, Nat.abs_cast] using h
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using h

theorem sLine_le_exp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    sLine t x ≤ 1 / (2 * t) * Real.exp (-(π / (2 * t) * |x|)) := by
  have hc : 0 < π / (2 * t) := by positivity
  have h1 : Real.exp (π / (2 * t) * |x|) ≤ 2 * Real.cosh (π / (2 * t) * x) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos hc, Real.cosh_eq]
    linarith [Real.exp_pos (-(π / (2 * t) * |x|))]
  have h2 := Real.exp_pos (π / (2 * t) * |x|)
  have h3 := Real.cosh_pos (π / (2 * t) * x)
  have h4 : (Real.cosh (π / (2 * t) * x))⁻¹ ≤ 2 * (Real.exp (π / (2 * t) * |x|))⁻¹ := by
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ h3 h2, one_mul]
    exact h1
  unfold sLine
  rw [Real.exp_neg]
  calc (Real.cosh (π / (2 * t) * x))⁻¹ / (4 * t)
      ≤ 2 * (Real.exp (π / (2 * t) * |x|))⁻¹ / (4 * t) := by gcongr
    _ = 1 / (2 * t) * (Real.exp (π / (2 * t) * |x|))⁻¹ := by ring

theorem summable_sLine {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable fun n : ℤ => sLine t (x + n * (2 * π)) := by
  have hc : 0 < π / (2 * t) := by positivity
  have hs := (summable_exp_int (r := π / (2 * t) * (2 * π)) (by positivity)).mul_left
    (Real.exp (π / (2 * t) * |x|) * (1 / (2 * t)))
  refine Summable.of_nonneg_of_le (fun n => (sLine_pos ht _).le) (fun n => ?_) hs
  rw [add_comm x]
  refine (sLine_shift ht _ x).trans ?_
  rw [mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ((sLine_le_exp ht _).trans (le_of_eq ?_)) (Real.exp_pos _).le
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  ring_nf

theorem continuous_tsum_sLine {t : ℝ} (ht : 0 < t) :
    Continuous fun x : ℝ => ∑' n : ℤ, sLine t (x + n * (2 * π)) := by
  have hc : 0 < π / (2 * t) := by positivity
  rw [continuous_iff_continuousAt]
  intro x₀
  have h : ContinuousOn (fun x : ℝ => ∑' n : ℤ, sLine t (x + n * (2 * π))) (Metric.ball x₀ 1) := by
    refine continuousOn_tsum (u := fun n : ℤ =>
      Real.exp (π / (2 * t)) * sLine t (x₀ + n * (2 * π)))
      (fun n => ((continuous_sLine t).comp (by fun_prop)).continuousOn)
      ((summable_sLine ht x₀).mul_left _) fun n x hx => ?_
    rw [Real.norm_of_nonneg (sLine_pos ht _).le]
    have he : x + n * (2 * π) = x₀ + n * (2 * π) + (x - x₀) := by ring
    rw [he]
    refine (sLine_shift ht _ _).trans (mul_le_mul_of_nonneg_right ?_ (sLine_pos ht _).le)
    refine Real.exp_le_exp.2 ?_
    have : |x - x₀| ≤ 1 := by
      rw [← Real.dist_eq]
      exact (Metric.mem_ball.1 hx).le
    nlinarith
  exact h.continuousAt (Metric.ball_mem_nhds x₀ one_pos)

end Periodization

/-- The circle kernel s, the periodization of sech(π x / 2t) / 4t. -/
def sCirc (t : ℝ) : Circ → ℝ := periodize (sLine t)

theorem sCirc_coe (t x : ℝ) : sCirc t (x : Circ) = ∑' n : ℤ, sLine t (x + n * (2 * π)) := rfl

theorem continuous_sCirc {t : ℝ} (ht : 0 < t) : Continuous (sCirc t) :=
  (continuous_tsum_sLine ht).quotient_lift _

theorem sCirc_pos {t : ℝ} (ht : 0 < t) (u : Circ) : 0 < sCirc t u := by
  induction u using QuotientAddGroup.induction_on with
  | H x => exact (summable_sLine ht x).tsum_pos (fun n => (sLine_pos ht _).le) 0 (sLine_pos ht _)

theorem sCirc_neg (t : ℝ) (u : Circ) : sCirc t (-u) = sCirc t u := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change sCirc t ((-x : ℝ) : Circ) = sCirc t (x : Circ)
    rw [sCirc_coe, sCirc_coe, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← sLine_neg]
    congr 1
    simp only [Equiv.neg_apply, Int.cast_neg]
    ring

theorem integrable_circ {E : Type*} [NormedAddCommGroup E] {f : Circ → E} (hf : Continuous f) :
    Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_sCirc {t : ℝ} (ht : 0 < t) : ∫ u, sCirc t u = 1 / 2 := by
  have h := integral_periodize (integrable_sLine ht) (continuous_sCirc ht).measurable
    (BM.const (1:ℝ))
  simpa [sCirc, integral_sLine ht] using h

/-- s as a half kernel on the circle. -/
def circHalf (t : ℝ) (ht : 0 < t) : HalfKernel Circ volume where
  s := sCirc t
  cont := continuous_sCirc ht
  pos := sCirc_pos ht
  even := sCirc_neg t
  int := integrable_circ (continuous_sCirc ht)
  half := integral_sCirc ht
  dom := by
    obtain ⟨M, hM⟩ := (isCompact_range (continuous_sCirc ht)).bddAbove
    exact ⟨fun _ => M, integrable_const M, Eventually.of_forall fun δ u => hM ⟨_, rfl⟩⟩

theorem circHalf_cv {t : ℝ} (ht : 0 < t) {f : Circ → ℝ} (hf : BM f) (x : ℝ) :
    (circHalf t ht).cv f x = ∫ u : ℝ, sLine t (x - u) * f (u : Circ) := by
  have hb : BM fun u : Circ => f (x - u) := by
    obtain ⟨N, hN⟩ := hf.bdd
    exact ⟨hf.meas.comp (measurable_id.const_sub _), N, fun y => hN _⟩
  have h := integral_periodize (integrable_sLine ht) (continuous_sCirc ht).measurable hb
  rw [(circHalf t ht).cv_eq]
  change ∫ u : Circ, sCirc t u • f (x - u) = _
  simp only [smul_eq_mul]
  calc ∫ u : Circ, sCirc t u * f (x - u)
      = ∫ u : Circ, f (x - u) * periodize (sLine t) u :=
        integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
    _ = ∫ u : ℝ, f (x - (u : Circ)) * sLine t u := h
    _ = ∫ u : ℝ, sLine t (x - u) * f (u : Circ) := by
        rw [← integral_sub_left_eq_self (fun u : ℝ => f (x - (u : Circ)) * sLine t u) volume x]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        rw [mul_comm, ← AddCircle.coe_sub, sub_sub_cancel]

section Poisson

/-- The Poisson kernel at height y, as a periodic function. -/
def aPer (y x : ℝ) : ℝ := Real.sinh y / (2 * π * (Real.cosh y - Real.cos x))

theorem aPer_periodic (y : ℝ) : Function.Periodic (aPer y) (2 * π) := fun x => by
  unfold aPer; rw [Real.cos_add_two_pi]

/-- The kernel a_y on the circle. -/
def aCirc (y : ℝ) : Circ → ℝ := (aPer_periodic y).lift

theorem aCirc_coe (y x : ℝ) :
    aCirc y (x : Circ) = Real.sinh y / (2 * π * (Real.cosh y - Real.cos x)) := rfl

theorem den_pos {y : ℝ} (hy : 0 < y) (x : ℝ) : 0 < Real.cosh y - Real.cos x :=
  sub_pos.2 ((Real.cos_le_one x).trans_lt (Real.one_lt_cosh.2 hy.ne'))

theorem aPer_pos {y : ℝ} (hy : 0 < y) (x : ℝ) : 0 < aPer y x := by
  have h1 := den_pos hy x
  have h2 := Real.sinh_pos_iff.2 hy
  unfold aPer
  positivity

theorem aCirc_pos {y : ℝ} (hy : 0 < y) (u : Circ) : 0 < aCirc y u := by
  induction u using QuotientAddGroup.induction_on with
  | H x => exact aPer_pos hy x

theorem continuous_aPer {y : ℝ} (hy : 0 < y) : Continuous (aPer y) := by
  have h : ∀ x : ℝ, 2 * π * (Real.cosh y - Real.cos x) ≠ 0 := fun x =>
    (mul_pos Real.two_pi_pos (den_pos hy x)).ne'
  have hc : Continuous fun x : ℝ => 2 * π * (Real.cosh y - Real.cos x) := by fun_prop
  exact continuous_const.div hc h

theorem continuous_aCirc {y : ℝ} (hy : 0 < y) : Continuous (aCirc y) :=
  (continuous_aPer hy).quotient_lift _

theorem aCirc_neg (y : ℝ) (u : Circ) : aCirc y (-u) = aCirc y u := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change aPer y (-x) = aPer y x
    unfold aPer
    rw [Real.cos_neg]

/-- coth(y/2) / 2π bounds a_y from above. -/
theorem aPer_le {y : ℝ} (hy : 0 < y) (x : ℝ) :
    aPer y x ≤ Real.cosh (y / 2) / Real.sinh (y / 2) / (2 * π) := by
  have hS : 0 < Real.sinh (y / 2) := Real.sinh_pos_iff.2 (by positivity)
  have h1 : Real.sinh y = 2 * Real.sinh (y / 2) * Real.cosh (y / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  have h2 : Real.cosh y - 1 = 2 * Real.sinh (y / 2) ^ 2 := by
    have h3 : Real.cosh y = Real.cosh (y / 2) ^ 2 + Real.sinh (y / 2) ^ 2 := by
      rw [← Real.cosh_two_mul]; ring_nf
    rw [h3, Real.cosh_sq]; ring
  have h4 : 2 * Real.sinh (y / 2) ^ 2 ≤ Real.cosh y - Real.cos x := by
    rw [← h2]; linarith [Real.cos_le_one x]
  have hC := Real.cosh_pos (y / 2)
  unfold aPer
  rw [h1]
  calc 2 * Real.sinh (y / 2) * Real.cosh (y / 2) / (2 * π * (Real.cosh y - Real.cos x))
      ≤ 2 * Real.sinh (y / 2) * Real.cosh (y / 2) / (2 * π * (2 * Real.sinh (y / 2) ^ 2)) := by
        gcongr
    _ = _ := by field_simp

/-- tanh(y/2) / 2π bounds a_y from below. -/
theorem le_aPer {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Real.sinh (y / 2) / Real.cosh (y / 2) / (2 * π) ≤ aPer y x := by
  have hS : 0 < Real.sinh (y / 2) := Real.sinh_pos_iff.2 (by positivity)
  have h1 : Real.sinh y = 2 * Real.sinh (y / 2) * Real.cosh (y / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  have h2 : Real.cosh y + 1 = 2 * Real.cosh (y / 2) ^ 2 := by
    have h3 : Real.cosh y = Real.cosh (y / 2) ^ 2 + Real.sinh (y / 2) ^ 2 := by
      rw [← Real.cosh_two_mul]; ring_nf
    rw [h3, Real.sinh_sq]; ring
  have h4 : Real.cosh y - Real.cos x ≤ 2 * Real.cosh (y / 2) ^ 2 := by
    rw [← h2]; linarith [Real.neg_one_le_cos x]
  have hC := Real.cosh_pos (y / 2)
  have h5 := den_pos hy x
  unfold aPer
  rw [h1]
  calc Real.sinh (y / 2) / Real.cosh (y / 2) / (2 * π)
      = 2 * Real.sinh (y / 2) * Real.cosh (y / 2) / (2 * π * (2 * Real.cosh (y / 2) ^ 2)) := by
        field_simp
    _ ≤ _ := by gcongr

/-- coth is decreasing. -/
theorem coth_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.cosh b / Real.sinh b ≤ Real.cosh a / Real.sinh a := by
  have h := Real.sinh_nonneg_iff.2 (sub_nonneg.2 hab)
  rw [Real.sinh_sub] at h
  rw [div_le_div_iff₀ (Real.sinh_pos_iff.2 (ha.trans_le hab)) (Real.sinh_pos_iff.2 ha)]
  linarith

theorem aCirc_le {y₀ y : ℝ} (h₀ : 0 < y₀) (hy : y₀ ≤ y) (u : Circ) :
    aCirc y u ≤ Real.cosh (y₀ / 2) / Real.sinh (y₀ / 2) / (2 * π) := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    refine (aPer_le (h₀.trans_le hy) x).trans ?_
    have := coth_anti (a := y₀ / 2) (b := y / 2) (by positivity) (by linarith)
    gcongr

/-- F_y(w) = (1 + e^{-y+iw}) / (2π (1 - e^{-y+iw})). -/
def poissonT (y : ℝ) (w : ℂ) : ℂ :=
  (1 + Complex.exp (-y + Complex.I * w)) / (2 * π * (1 - Complex.exp (-y + Complex.I * w)))

theorem poissonT_shift (y η u : ℝ) : poissonT y (u + η * Complex.I) = poissonT (y + η) u := by
  have : (-y + Complex.I * (u + η * Complex.I) : ℂ) = -(y + η : ℝ) + Complex.I * u := by
    push_cast
    linear_combination (η:ℂ) * Complex.I_mul_I
  unfold poissonT
  rw [this]

theorem poissonT_re {y : ℝ} (hy : 0 < y) (x : ℝ) : (poissonT y x).re = aPer y x := by
  have he : Complex.exp (-y + Complex.I * x) =
      ⟨Real.exp (-y) * Real.cos x, Real.exp (-y) * Real.sin x⟩ := by
    apply Complex.ext
    · rw [Complex.exp_re]; simp
    · rw [Complex.exp_im]; simp
  set r := Real.exp (-y) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hy)
  have hey : Real.exp y = r⁻¹ := by rw [hr, Real.exp_neg, inv_inv]
  have hsq := Real.sin_sq_add_cos_sq x
  have hden : 0 < 1 - 2 * r * Real.cos x + r ^ 2 := by
    nlinarith [Real.cos_le_one x, sq_nonneg (1 - r), mul_nonneg hr0.le (sub_nonneg.2 (Real.cos_le_one x)),
      sq_pos_of_pos (sub_pos.2 hr1)]
  unfold poissonT
  rw [he]
  have hd : (2 * π * (1 - (⟨r * Real.cos x, r * Real.sin x⟩ : ℂ)) : ℂ) =
      ⟨2 * π * (1 - r * Real.cos x), -(2 * π * (r * Real.sin x))⟩ := by
    apply Complex.ext <;> simp
  have hn : (1 + (⟨r * Real.cos x, r * Real.sin x⟩ : ℂ) : ℂ) =
      ⟨1 + r * Real.cos x, r * Real.sin x⟩ := by apply Complex.ext <;> simp
  rw [hd, hn, Complex.div_re, Complex.normSq_mk]
  have hp := Real.pi_pos
  have hN : 2 * π * (1 - r * Real.cos x) * (2 * π * (1 - r * Real.cos x)) +
      -(2 * π * (r * Real.sin x)) * -(2 * π * (r * Real.sin x)) =
      (2 * π) ^ 2 * (1 - 2 * r * Real.cos x + r ^ 2) := by
    linear_combination (2 * π) ^ 2 * r ^ 2 * hsq
  have hA : aPer y x = (1 - r ^ 2) / (2 * π * (1 - 2 * r * Real.cos x + r ^ 2)) := by
    have hC : Real.cosh y - Real.cos x = (1 - 2 * r * Real.cos x + r ^ 2) / (2 * r) := by
      rw [Real.cosh_eq, hey, ← hr]; field_simp; ring
    have hS : Real.sinh y = (1 - r ^ 2) / (2 * r) := by
      rw [Real.sinh_eq, hey, ← hr]; field_simp
    unfold aPer
    rw [hC, hS]
    field_simp
  rw [hN, hA]
  simp only
  generalize 1 - 2 * r * Real.cos x + r ^ 2 = D at hden ⊢
  field_simp
  linear_combination (-r ^ 2) * hsq

theorem norm_exp_strip (y : ℝ) (w : ℂ) :
    ‖Complex.exp (-y + Complex.I * w)‖ = Real.exp (-(y + w.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

theorem one_sub_exp_norm {y t : ℝ} (hy : t < y) {w : ℂ} (hw : |w.im| ≤ t) :
    1 - Real.exp (-(y - t)) ≤ ‖1 - Complex.exp (-y + Complex.I * w)‖ := by
  have h1 := norm_sub_norm_le (1:ℂ) (Complex.exp (-y + Complex.I * w))
  rw [norm_one, norm_exp_strip] at h1
  have h2 : Real.exp (-(y + w.im)) ≤ Real.exp (-(y - t)) :=
    Real.exp_le_exp.2 (by linarith [neg_le_of_abs_le hw])
  linarith

theorem poissonT_bound {y t : ℝ} (hy : t < y) {w : ℂ} (hw : |w.im| ≤ t) :
    ‖poissonT y w‖ ≤ 2 / (2 * π * (1 - Real.exp (-(y - t)))) := by
  have h0 : 0 < 1 - Real.exp (-(y - t)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h1 := one_sub_exp_norm hy hw
  have h2 : ‖Complex.exp (-y + Complex.I * w)‖ ≤ 1 := by
    rw [norm_exp_strip]
    exact Real.exp_le_one_iff.2 (by linarith [neg_le_of_abs_le hw])
  have h3 : ‖1 + Complex.exp (-y + Complex.I * w)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; linarith
  unfold poissonT
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat]
  gcongr

theorem poissonT_differentiableAt {y t : ℝ} (hy : t < y) {w : ℂ} (hw : |w.im| ≤ t) :
    DifferentiableAt ℂ (poissonT y) w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 + Complex.exp (-y + Complex.I * w)) w := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => 2 * π * (1 - Complex.exp (-y + Complex.I * w))) w := by
    fun_prop
  refine h1.div h2 ?_
  refine mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')) ?_
  have h0 : 0 < 1 - Real.exp (-(y - t)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  exact norm_pos_iff.1 (h0.trans_le (one_sub_exp_norm hy hw))

/-- a_y = s * (a_{y+t} + a_{y-t}) on the circle for y > t. -/
theorem aCirc_shift {y t : ℝ} (ht : 0 < t) (hy : t < y) (x : ℝ) :
    ∫ u : ℝ, sLine t (x - u) * (aPer (y + t) u + aPer (y - t) u) = aPer y x := by
  have h := strip_shift_re (G := poissonT y) ht
    (fun w hw => (poissonT_differentiableAt hy hw).continuousAt.continuousWithinAt)
    (fun w hw => (poissonT_differentiableAt hy (le_of_lt hw)).differentiableWithinAt)
    (fun w hw => poissonT_bound hy hw) x
  rw [poissonT_re (ht.trans hy)] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h1 := poissonT_shift y t u
  have h2 := poissonT_shift y (-t) u
  simp only
  have hp : 0 < y + t := by linarith
  have hm : 0 < y + -t := by linarith
  rw [h1, show (u:ℂ) - t * Complex.I = u + ((-t : ℝ):ℂ) * Complex.I by push_cast; ring, h2,
    poissonT_re hp, poissonT_re hm, ← sub_eq_add_neg]

/-- The substitution u = 2 arctan(tanh(y/2) v). -/
def half (y v : ℝ) : ℝ := 2 * Real.arctan (Real.sinh (y / 2) / Real.cosh (y / 2) * v)

theorem half_deriv (y v : ℝ) : HasDerivAt (half y)
    (2 * (1 / (1 + (Real.sinh (y / 2) / Real.cosh (y / 2) * v) ^ 2) *
      (Real.sinh (y / 2) / Real.cosh (y / 2)))) v := by
  have h := ((hasDerivAt_id v).const_mul (Real.sinh (y / 2) / Real.cosh (y / 2))).arctan.const_mul 2
  unfold half
  simpa using h

theorem half_image {y : ℝ} (hy : 0 < y) : half y '' univ = Ioo (-π) π := by
  have hκ : 0 < Real.sinh (y / 2) / Real.cosh (y / 2) :=
    div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  ext u
  constructor
  · rintro ⟨v, -, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan (Real.sinh (y / 2) / Real.cosh (y / 2) * v)
    have h2 := Real.arctan_lt_pi_div_two (Real.sinh (y / 2) / Real.cosh (y / 2) * v)
    unfold half
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨(Real.sinh (y / 2) / Real.cosh (y / 2))⁻¹ * Real.tan (u / 2), mem_univ _, ?_⟩
    unfold half
    rw [mul_inv_cancel_left₀ hκ.ne', Real.arctan_tan (by linarith) (by linarith)]
    ring

theorem half_injective {y : ℝ} (hy : 0 < y) : Function.Injective (half y) := by
  have hκ : 0 < Real.sinh (y / 2) / Real.cosh (y / 2) :=
    div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  intro v w h
  unfold half at h
  exact mul_left_cancel₀ hκ.ne' (Real.arctan_injective (mul_left_cancel₀ two_ne_zero h))

theorem half_jacobian {y : ℝ} (hy : 0 < y) (v : ℝ) :
    |2 * (1 / (1 + (Real.sinh (y / 2) / Real.cosh (y / 2) * v) ^ 2) *
      (Real.sinh (y / 2) / Real.cosh (y / 2)))| * aPer y (half y v) = aLine 1 v := by
  have hS : 0 < Real.sinh (y / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hC := Real.cosh_pos (y / 2)
  have hCS : Real.cosh (y / 2) ^ 2 = Real.sinh (y / 2) ^ 2 + 1 := Real.cosh_sq _
  have h1 : Real.sinh y = 2 * Real.sinh (y / 2) * Real.cosh (y / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  have h2 : Real.cosh y = Real.cosh (y / 2) ^ 2 + Real.sinh (y / 2) ^ 2 := by
    rw [← Real.cosh_two_mul]; ring_nf
  set S := Real.sinh (y / 2)
  set C := Real.cosh (y / 2)
  have hcos : Real.cos (half y v) = 2 * (1 / (1 + (S / C * v) ^ 2)) - 1 := by
    unfold half
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
  have hpos : 0 < C ^ 2 + S ^ 2 * v ^ 2 := by positivity
  have hp := Real.pi_pos
  rw [abs_of_pos (by positivity)]
  unfold aPer aLine
  rw [hcos, h1, h2]
  have hden : C ^ 2 + S ^ 2 - (2 * (1 / (1 + (S / C * v) ^ 2)) - 1) =
      2 * S ^ 2 * C ^ 2 * (1 + v ^ 2) / (C ^ 2 + S ^ 2 * v ^ 2) := by
    have : 1 + (S / C * v) ^ 2 = (C ^ 2 + S ^ 2 * v ^ 2) / C ^ 2 := by field_simp
    rw [this]
    field_simp
    linear_combination (C ^ 2 - S ^ 2 * v ^ 2) * hCS
  have hfac : 2 * (1 / (1 + (S / C * v) ^ 2) * (S / C)) =
      2 * S * C / (C ^ 2 + S ^ 2 * v ^ 2) := by
    have : 1 + (S / C * v) ^ 2 = (C ^ 2 + S ^ 2 * v ^ 2) / C ^ 2 := by field_simp
    rw [this]
    field_simp
  rw [hden, hfac]
  field_simp
  ring

/-- Integrals against a_y as integrals against the Cauchy density. -/
theorem integral_aCirc_mul {y : ℝ} (hy : 0 < y) (f : Circ → ℝ) :
    ∫ u, f u * aCirc y u = ∫ v : ℝ, f (half y v : ℝ) * aLine 1 v := by
  have h1 := AddCircle.integral_preimage (2 * π) (-π) fun u : Circ => f u * aCirc y u
  rw [← h1, show -π + 2 * π = π by ring, integral_Ioc_eq_integral_Ioo, ← half_image hy,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun v _ => (half_deriv y v).hasDerivWithinAt) (half_injective hy).injOn, setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [← half_jacobian hy v]
  change _ * (_ * aPer y (half y v)) = _
  ring

theorem integral_aCirc {y : ℝ} (hy : 0 < y) : ∫ u, aCirc y u = 1 := by
  have h := integral_aCirc_mul hy fun _ => 1
  simpa [integral_aLine_one] using h

theorem continuous_half (y : ℝ) : Continuous (half y) := by
  have h : Continuous fun v : ℝ => Real.sinh (y / 2) / Real.cosh (y / 2) * v := by fun_prop
  exact continuous_const.mul (Real.continuous_arctan.comp h)

theorem tendsto_half (v : ℝ) : Tendsto (fun ε => half ε v) (𝓝 0) (𝓝 0) := by
  have h0 : ∀ ε : ℝ, Real.cosh (ε / 2) ≠ 0 := fun ε => (Real.cosh_pos _).ne'
  have h1 : Continuous fun ε : ℝ => Real.sinh (ε / 2) := by fun_prop
  have h2 : Continuous fun ε : ℝ => Real.cosh (ε / 2) := by fun_prop
  have h3 : Continuous fun ε : ℝ => Real.sinh (ε / 2) / Real.cosh (ε / 2) * v :=
    (h1.div h2 h0).mul continuous_const
  have h4 : Continuous fun ε : ℝ => half ε v :=
    continuous_const.mul (Real.continuous_arctan.comp h3)
  have h5 := h4.tendsto 0
  have h6 : half 0 v = 0 := by simp [half]
  rwa [h6] at h5

/-- a_ε is an approximate identity on the circle. -/
theorem tendsto_aCirc_conv {f : Circ → ℝ} (hf : Continuous f) (x : Circ) :
    Tendsto (fun ε => ∫ u, f (x - u) * aCirc ε u) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨M, hM⟩ := (isCompact_range hf.norm).bddAbove
  have hM' : ∀ u, ‖f u‖ ≤ M := fun u => hM ⟨u, rfl⟩
  have hg : Continuous fun r : ℝ => f (x - (r : Circ)) :=
    hf.comp (continuous_const.sub (AddCircle.continuous_mk' _))
  have he : ∀ ε ∈ Ioi (0:ℝ), ∫ v : ℝ, f (x - (half ε v : ℝ)) * aLine 1 v =
      ∫ u, f (x - u) * aCirc ε u := fun ε hε =>
    (integral_aCirc_mul hε fun u => f (x - u)).symm
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall he) ?_
  have hl : ∫ v, f x * aLine 1 v = f x := by rw [integral_const_mul, integral_aLine_one, mul_one]
  rw [← hl]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => M * aLine 1 v)
    (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => Eventually.of_forall fun v => ?_)
    (integrable_aLine_one.const_mul M) (Eventually.of_forall fun v => ?_)
  · exact ((hg.comp (continuous_half ε)).mul (continuous_aLine one_pos)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (aLine_pos one_pos v).le]
    exact mul_le_mul_of_nonneg_right (hM' _) (aLine_pos one_pos v).le
  · have h3 := (hg.tendsto 0).comp (tendsto_half v)
    have h4 : f (x - ((0:ℝ) : Circ)) = f x := by simp
    rw [h4] at h3
    exact (h3.mono_left nhdsWithin_le_nhds).mul_const _

theorem tendsto_aCirc_height {y : ℝ} (hy : 0 < y) (u : Circ) :
    Tendsto (fun ε : ℝ => aCirc (y + ε) u) (𝓝[>] 0) (𝓝 (aCirc y u)) := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    have h0 : Continuous fun ε : ℝ => y + ε := by fun_prop
    have h1 : Tendsto (fun ε : ℝ => y + ε) (𝓝 0) (𝓝 y) := by simpa using h0.tendsto 0
    have h2 := (Real.continuous_sinh.tendsto y).comp h1
    have h3 : Tendsto (fun ε : ℝ => 2 * π * (Real.cosh (y + ε) - Real.cos x)) (𝓝 0)
        (𝓝 (2 * π * (Real.cosh y - Real.cos x))) :=
      (((Real.continuous_cosh.tendsto y).comp h1).sub_const _).const_mul _
    exact (h2.div h3 (mul_pos Real.two_pi_pos (den_pos hy x)).ne').mono_left nhdsWithin_le_nhds

theorem aCirc_bm {y : ℝ} (hy : 0 < y) : BM (aCirc y) :=
  ⟨(continuous_aCirc hy).measurable, _, fun u => by
    rw [Real.norm_of_nonneg (aCirc_pos hy u).le]; exact aCirc_le hy le_rfl u⟩

/-- a_y = s * a_{y+t} + s * a_{y-t}. -/
theorem aCirc_step {y t : ℝ} (ht : 0 < t) (hy : t < y) (u : Circ) :
    aCirc y u = (circHalf t ht).cv (aCirc (y + t)) u + (circHalf t ht).cv (aCirc (y - t)) u := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    have hp : 0 < y + t := by linarith
    have hm : 0 < y - t := by linarith
    have isx : Integrable fun u => sLine t (x - u) := (integrable_sLine ht).comp_sub_left x
    have hi : ∀ {z : ℝ}, 0 < z → Integrable fun u : ℝ => sLine t (x - u) * aCirc z (u : Circ) := by
      intro z hz
      refine isx.mul_bdd (c := Real.cosh (z / 2) / Real.sinh (z / 2) / (2 * π))
        (continuous_aPer hz).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
      change ‖aPer z u‖ ≤ _
      rw [Real.norm_of_nonneg (aPer_pos hz u).le]
      exact aPer_le hz u
    have h1 := circHalf_cv ht (aCirc_bm hp) x
    have h2 := circHalf_cv ht (aCirc_bm hm) x
    change aCirc y (x : Circ) = (circHalf t ht).cv (aCirc (y + t)) (x : Circ) +
      (circHalf t ht).cv (aCirc (y - t)) (x : Circ)
    rw [h1, h2, ← integral_add (hi hp) (hi hm)]
    change aPer y x = _
    rw [← aCirc_shift ht hy x]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change _ = sLine t (x - u) * aPer (y + t) u + sLine t (x - u) * aPer (y - t) u
    ring

/-- a_t = s + s * a_{2t} on the circle. -/
theorem aCirc_first {t : ℝ} (ht : 0 < t) (u : Circ) :
    aCirc t u = sCirc t u + (circHalf t ht).cv (aCirc (2 * t)) u := by
  have h1 := tendsto_aCirc_height ht u
  have h2 := tendsto_aCirc_conv (continuous_sCirc ht) u
  have h3 : Tendsto (fun ε => (circHalf t ht).cv (aCirc (2 * t + ε)) u) (𝓝[>] 0)
      (𝓝 ((circHalf t ht).cv (aCirc (2 * t)) u)) := by
    simp only [HalfKernel.cv]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.cosh (2 * t / 2) / Real.sinh (2 * t / 2) / (2 * π)) ?_ ?_
      (integrable_const _) (Eventually.of_forall fun v => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0:ℝ) < ε := hε
      exact ((continuous_aCirc (by positivity)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0:ℝ) < ε := hε
      refine Eventually.of_forall fun v => ?_
      rw [Real.norm_of_nonneg (aCirc_pos (by positivity) _).le]
      exact aCirc_le (by positivity) (by linarith) _
    · exact tendsto_aCirc_height (by positivity) _
  refine tendsto_nhds_unique h1 ((h2.add h3).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0:ℝ) < ε := hε
  have h := aCirc_step ht (show t < t + ε by linarith) u
  rw [show t + ε + t = 2 * t + ε by ring, show t + ε - t = ε by ring] at h
  rw [h, add_comm]
  congr 1
  rw [(circHalf t ht).cv_swap]
  rfl

end Poisson

#print axioms integral_periodize
#print axioms circHalf
#print axioms circHalf_cv
#print axioms aCirc_step
#print axioms aCirc_first
#print axioms integral_aCirc
end XXZ.AnnalsGibbs.TBA
end
