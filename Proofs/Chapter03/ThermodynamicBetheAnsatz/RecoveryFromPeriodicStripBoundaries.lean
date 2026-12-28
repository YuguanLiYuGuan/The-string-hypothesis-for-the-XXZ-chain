import AnnalsGibbs.ClaudeTBAFourier

/-!
The shift formula (3.25) in both geometries.  On the circle it follows from the line by
unfolding the periodization.  Shifts by ± i y with |y| < t instead of ± i t give the kernel
s(x + iy) + s(x - iy), whose transform is cosh(yk)/cosh(tk).  It lies between two multiples
of s, with constants depending only on y/t.
-/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

/-! ### The kernel of cosh(yk)/cosh(tk) on the line -/

/-- s(x + iy) + s(x - iy) for |y| < t. -/
def kL (t y x : ℝ) : ℝ := Plane.kap (|y| / π) (t / π) x

variable {t y : ℝ}

theorem angle_lt (ht : 0 < t) (hy : |y| < t) : 0 ≤ |y| / π ∧ |y| / π < t / π :=
  ⟨div_nonneg (abs_nonneg _) Real.pi_pos.le, div_lt_div_of_pos_right hy Real.pi_pos⟩

theorem cos_pos_of_lt (ht : 0 < t) (hy : |y| < t) : 0 < Real.cos (π / (2*t) * y) := by
  have hc : 0 < π / (2*t) := by positivity
  have h1 : |π / (2*t) * y| < π / 2 := by
    rw [abs_mul, abs_of_pos hc]
    calc π / (2*t) * |y| < π / (2*t) * t := mul_lt_mul_of_pos_left hy hc
      _ = π / 2 := by field_simp
  exact Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩

theorem kL_formula (ht : 0 < t) (y x : ℝ) : kL t y x =
    Real.cos (π / (2*t) * y) * Real.cosh (π / (2*t) * x) /
      (2 * t * (Real.sinh (π / (2*t) * x) ^ 2 + Real.cos (π / (2*t) * y) ^ 2)) := by
  have hπ := Real.pi_pos
  have e1 : x / (2 * (t / π)) = π / (2*t) * x := by field_simp
  have e2 : π * (|y| / π) / (2 * (t / π)) = |π / (2*t) * y| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / (2*t))]; field_simp
  unfold kL Plane.kap
  rw [e1, e2, Real.cos_abs, show 2 * π * (t / π) = 2 * t by field_simp]

theorem kL_pos (ht : 0 < t) (hy : |y| < t) (x : ℝ) : 0 < kL t y x :=
  Plane.kap_pos (angle_lt ht hy).1 (angle_lt ht hy).2 x

theorem kL_neg (t y x : ℝ) : kL t y (-x) = kL t y x := Plane.kap_neg _ _ x

theorem continuous_kL (ht : 0 < t) (hy : |y| < t) : Continuous (kL t y) :=
  Plane.continuous_kap (angle_lt ht hy).1 (angle_lt ht hy).2

theorem integrable_kL (ht : 0 < t) (hy : |y| < t) : Integrable (kL t y) :=
  Plane.integrable_kap (angle_lt ht hy).1 (angle_lt ht hy).2

/-- The upper bound by a multiple of s. -/
theorem kL_le (ht : 0 < t) (hy : |y| < t) (x : ℝ) :
    kL t y x ≤ 2 / Real.cos (π / (2*t) * y) * sLine t x := by
  have ha := cos_pos_of_lt ht hy
  have ha1 := Real.cos_le_one (π / (2*t) * y)
  have hC := Real.one_le_cosh (π / (2*t) * x)
  have hS := Real.cosh_sq (π / (2*t) * x)
  rw [kL_formula ht]
  unfold sLine
  generalize Real.cos (π / (2*t) * y) = a at *
  generalize Real.cosh (π / (2*t) * x) = C at *
  rw [show Real.sinh (π / (2*t) * x) ^ 2 = C ^ 2 - 1 by linarith]
  have hC0 : 0 < C := by linarith
  have h1 : 0 < C ^ 2 - 1 + a ^ 2 := by nlinarith
  rw [show 2 / a * (C⁻¹ / (4 * t)) = 1 / (2 * t * (a * C)) by field_simp; norm_num,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (a * C) ^ 2 ≤ C ^ 2 - 1 + a ^ 2 := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1 - a ^ 2) (by nlinarith : 0 ≤ C ^ 2 - 1)]
  nlinarith

/-- The lower bound by a multiple of s. -/
theorem kL_ge (ht : 0 < t) (hy : |y| < t) (x : ℝ) :
    2 * Real.cos (π / (2*t) * y) * sLine t x ≤ kL t y x := by
  have ha := cos_pos_of_lt ht hy
  have ha1 := Real.cos_le_one (π / (2*t) * y)
  have hC := Real.one_le_cosh (π / (2*t) * x)
  have hS := Real.cosh_sq (π / (2*t) * x)
  rw [kL_formula ht]
  unfold sLine
  generalize Real.cos (π / (2*t) * y) = a at *
  generalize Real.cosh (π / (2*t) * x) = C at *
  rw [show Real.sinh (π / (2*t) * x) ^ 2 = C ^ 2 - 1 by linarith]
  have hC0 : 0 < C := by linarith
  have h1 : 0 < C ^ 2 - 1 + a ^ 2 := by nlinarith
  rw [show 2 * a * (C⁻¹ / (4 * t)) = a / (2 * t * C) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : C ^ 2 - 1 + a ^ 2 ≤ C ^ 2 := by nlinarith
  have h3 : 0 < a * (2 * t) := by positivity
  nlinarith

/-- The transform cosh(yk)/cosh(tk) on the line. -/
theorem fourier_kL (ht : 0 < t) (hy : |y| < t) (k : ℝ) :
    ∫ x : ℝ, cexp (k * x * I) * kL t y x = ((Real.cosh (y * k) / Real.cosh (t * k) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have h := Plane.fourier_kap (angle_lt ht hy).1 (angle_lt ht hy).2 k
  rw [show π * (|y| / π) * k = |y| * k by field_simp, show π * (t / π) * k = t * k by field_simp] at h
  refine h.trans ?_
  congr 2
  rcases abs_choice y with e | e <;> rw [e]
  rw [neg_mul, Real.cosh_neg]

/-! ### Shifts on the line -/

section LineShift
variable {G S : ℂ → ℂ} {M K c b : ℝ}

theorem im_shift (w : ℂ) (r : ℝ) : (w + (r:ℂ) * I).im = w.im + r := by simp
theorem re_shift (w : ℂ) (r : ℝ) : (w + (r:ℂ) * I).re = w.re := by simp

theorem half_strip {w : ℂ} (hw : |w.im| ≤ |b/2|) :
    |(w + ((b/2 : ℝ) : ℂ) * I).im| ≤ |b| ∧ |(w + ((-(b/2) : ℝ) : ℂ) * I).im| ≤ |b| := by
  have h4 : |b/2| = |b|/2 := by rw [abs_div]; norm_num
  rw [im_shift, im_shift]
  have h3 := abs_add_le w.im (b/2)
  have h5 := abs_add_le w.im (-(b/2))
  rw [abs_neg] at h5
  rw [h4] at hw h3 h5
  constructor <;> linarith

/-- sech(c (x - v)) ≤ e^{c|x|} sech(c v). -/
theorem sech_shift (hc : 0 < c) (x v : ℝ) :
    (Real.cosh (c * (x - v)))⁻¹ ≤ Real.exp (c * |x|) * (Real.cosh (c * v))⁻¹ := by
  have h3 := cosh_shift (-(c * v)) (c * x)
  rw [Real.cosh_neg, abs_mul, abs_of_pos hc, show -(c * v) + c * x = c * (x - v) by ring] at h3
  have h5 := Real.cosh_pos (c * v)
  have h6 := Real.cosh_pos (c * (x - v))
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h6 h5, one_mul]
  exact h3

/-- Moving the contour in a convolution: S * G(· + ib) = S(· + ib) * G. -/
theorem contour_move (hc : 0 < c) (hK : 0 ≤ K)
    (hS : ∀ w : ℂ, |w.im| ≤ |b| → DifferentiableAt ℂ S w)
    (hSb : ∀ w : ℂ, |w.im| ≤ |b| → ‖S w‖ ≤ K * (Real.cosh (c * w.re))⁻¹)
    (hd : ∀ w : ℂ, |w.im| ≤ |b| → DifferentiableAt ℂ G w)
    (hM : ∀ w : ℂ, |w.im| ≤ |b| → ‖G w‖ ≤ M) (x : ℝ) :
    ∫ u : ℝ, S ((x - u : ℝ) : ℂ) * G (u + (b:ℂ) * I) =
      ∫ u : ℝ, S (((x - u : ℝ) : ℂ) + (b:ℂ) * I) * G u := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  let F : ℂ → ℂ := fun w => S (x - (w + ((-(b/2) : ℝ) : ℂ) * I)) * G (w + ((b/2 : ℝ) : ℂ) * I)
  have him : ∀ w : ℂ, |w.im| ≤ |b/2| → |(x - (w + ((-(b/2) : ℝ) : ℂ) * I)).im| ≤ |b| := fun w hw => by
    rw [sub_im, ofReal_im, zero_sub, abs_neg]; exact (half_strip hw).2
  have hF1 : ∀ w : ℂ, |w.im| ≤ |b/2| → DifferentiableAt ℂ F w := fun w hw =>
    DifferentiableAt.mul
      (DifferentiableAt.comp (g := S) (f := fun w : ℂ => x - (w + ((-(b/2) : ℝ) : ℂ) * I)) w
        (hS _ (him w hw)) (by fun_prop))
      (DifferentiableAt.comp (g := G) (f := fun w : ℂ => w + ((b/2 : ℝ) : ℂ) * I) w
        (hd _ (half_strip hw).1) (by fun_prop))
  have hF2 : ∀ w : ℂ, |w.im| ≤ |b/2| →
      ‖F w‖ ≤ (K * M * Real.exp (c * |x|)) * (Real.cosh (c * w.re))⁻¹ := fun w hw => by
    have h2 := hSb _ (him w hw)
    have h3 := hM _ (half_strip hw).1
    rw [sub_re, ofReal_re, re_shift] at h2
    have h5 := sech_shift hc x w.re
    have h6 := Real.cosh_pos (c * w.re)
    change ‖S _ * G _‖ ≤ _
    rw [norm_mul]
    calc _ ≤ (K * (Real.exp (c * |x|) * (Real.cosh (c * w.re))⁻¹)) * M :=
          mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h5 hK)) h3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e1 := Plane.line_shift (b := b/2) hc hF1 hF2
  have e2 := Plane.line_shift (b := -(b/2)) hc
    (fun w hw => hF1 w (by rwa [abs_neg] at hw)) (fun w hw => hF2 w (by rwa [abs_neg] at hw))
  have g1 : ∀ u : ℝ, F (u + ((b/2 : ℝ) : ℂ) * I) = S ((x - u : ℝ) : ℂ) * G (u + (b:ℂ) * I) := by
    intro u
    change S _ * G _ = _
    congr 2 <;> push_cast <;> ring
  have g2 : ∀ u : ℝ, F (u + ((-(b/2) : ℝ) : ℂ) * I) =
      S (((x - u : ℝ) : ℂ) + (b:ℂ) * I) * G u := by
    intro u
    change S _ * G _ = _
    congr 2 <;> push_cast <;> ring
  simp only [g1] at e1
  simp only [g2] at e2
  exact e1.trans e2.symm

theorem contour_int (hc : 0 < c)
    (hS : ∀ w : ℂ, |w.im| ≤ |b| → DifferentiableAt ℂ S w)
    (hSb : ∀ w : ℂ, |w.im| ≤ |b| → ‖S w‖ ≤ K * (Real.cosh (c * w.re))⁻¹)
    (hd : ∀ w : ℂ, |w.im| ≤ |b| → DifferentiableAt ℂ G w)
    (hM : ∀ w : ℂ, |w.im| ≤ |b| → ‖G w‖ ≤ M) (x : ℝ) {r r' : ℝ} (hr : |r| ≤ |b|) (hr' : |r'| ≤ |b|) :
    Integrable fun u : ℝ => S (((x - u : ℝ) : ℂ) + (r:ℂ) * I) * G (u + (r':ℂ) * I) := by
  have h1 : Continuous fun u : ℝ => G (u + (r':ℂ) * I) :=
    continuous_iff_continuousAt.2 fun u => ContinuousAt.comp (f := fun u : ℝ => (u:ℂ) + (r':ℂ) * I)
      (hd _ (by rw [im_shift, ofReal_im, zero_add]; exact hr')).continuousAt (by fun_prop)
  have h2 : Continuous fun u : ℝ => S (((x - u : ℝ) : ℂ) + (r:ℂ) * I) :=
    continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (f := fun u : ℝ => ((x - u : ℝ) : ℂ) + (r:ℂ) * I)
        (hS _ (by rw [im_shift, ofReal_im, zero_add]; exact hr)).continuousAt (by fun_prop)
  refine Integrable.mul_bdd (c := M) ?_ h1.aestronglyMeasurable (Eventually.of_forall fun u =>
    hM _ (by rw [im_shift, ofReal_im, zero_add]; exact hr'))
  refine (((integrable_sech hc.ne').comp_sub_left x).const_mul K).mono' h2.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  have h3 := hSb (((x - u : ℝ) : ℂ) + (r:ℂ) * I) (by rw [im_shift, ofReal_im, zero_add]; exact hr)
  rwa [re_shift, ofReal_re] at h3

/-- Shifts by ± ib of G are shifts of the kernel. -/
theorem contour_pair (hc : 0 < c) (hK : 0 ≤ K)
    (hS : ∀ w : ℂ, |w.im| ≤ |b| → DifferentiableAt ℂ S w)
    (hSb : ∀ w : ℂ, |w.im| ≤ |b| → ‖S w‖ ≤ K * (Real.cosh (c * w.re))⁻¹)
    (hd : ∀ w : ℂ, |w.im| ≤ |b| → DifferentiableAt ℂ G w)
    (hM : ∀ w : ℂ, |w.im| ≤ |b| → ‖G w‖ ≤ M) (x : ℝ) :
    ∫ u : ℝ, S ((x - u : ℝ) : ℂ) * (G (u + (b:ℂ) * I) + G (u - (b:ℂ) * I)) =
      ∫ u : ℝ, (S (((x - u : ℝ) : ℂ) + (b:ℂ) * I) + S (((x - u : ℝ) : ℂ) - (b:ℂ) * I)) * G u := by
  have h1 := contour_move hc hK hS hSb hd hM x
  have h2 := contour_move (S := S) (G := G) (b := -b) hc hK (by rwa [abs_neg]) (by rwa [abs_neg])
    (by rwa [abs_neg]) (by rwa [abs_neg]) x
  have hm : ∀ v : ℂ, v + ((-b : ℝ) : ℂ) * I = v - (b:ℂ) * I := fun v => by push_cast; ring
  have h0 : ∀ v : ℂ, v + ((0 : ℝ) : ℂ) * I = v := fun v => by simp
  have i1 := contour_int hc hS hSb hd hM x (r := 0) (r' := b) (by simp) le_rfl
  have i2 := contour_int hc hS hSb hd hM x (r := 0) (r' := -b) (by simp) (abs_neg b).le
  have i3 := contour_int hc hS hSb hd hM x (r := b) (r' := 0) le_rfl (by simp)
  have i4 := contour_int hc hS hSb hd hM x (r := -b) (r' := 0) (abs_neg b).le (by simp)
  simp only [h0] at i1 i2 i3 i4
  simp only [hm] at h2 i2 i4
  simp only [mul_add, add_mul]
  rw [integral_add i1 i2, integral_add i3 i4, h1, h2]

end LineShift

/-- Shifts by ± iy with |y| < t: s * (G(· + iy) + G(· - iy)) is the convolution of G with the
kernel of cosh(yk)/cosh(tk). -/
theorem line_shift_y {G : ℂ → ℂ} {M : ℝ} (ht : 0 < t) (hy : |y| < t)
    (hd : ∀ w : ℂ, |w.im| ≤ |y| → DifferentiableAt ℂ G w)
    (hM : ∀ w : ℂ, |w.im| ≤ |y| → ‖G w‖ ≤ M) (x : ℝ) :
    ∫ u : ℝ, (sLine t (x - u) : ℂ) * (G (u + y * I) + G (u - y * I)) =
      ∫ u : ℝ, (kL t y (x - u) : ℂ) * G u := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := angle_lt ht hy
  have hy1 : π * (|y| / π) = |y| := by field_simp
  have hc := Plane.cos_angle_pos h0 h1
  have htp : 0 < t / π := by positivity
  have h := contour_pair (S := Plane.sC (t/π)) (b := |y|) (by positivity : 0 < 1 / (2 * (t/π)))
    (by positivity) (fun w hw => Plane.differentiableAt_sC h0 h1 (by rw [hy1]; rwa [abs_abs] at hw))
    (fun w hw => Plane.sC_norm h0 h1 (by rw [hy1]; rwa [abs_abs] at hw))
    (fun w hw => hd w (by rwa [abs_abs] at hw)) (fun w hw => hM w (by rwa [abs_abs] at hw)) x
  have hs : ∀ v : ℝ, Plane.sC (t/π) (v:ℂ) = (sLine t v : ℂ) := fun v => by
    rw [Plane.sC_ofReal, Plane.sP_eq htp, show π * (t/π) = t by field_simp]
  have hk : ∀ v : ℝ, Plane.sC (t/π) ((v:ℂ) + (|y| : ℝ) * I) + Plane.sC (t/π) ((v:ℂ) - (|y| : ℝ) * I) =
      (kL t y v : ℂ) := fun v => by
    unfold kL; rw [Plane.kap_eq h0 h1, hy1]
  have hG : ∀ u : ℝ, G (u + (|y| : ℝ) * I) + G (u - (|y| : ℝ) * I) = G (u + y * I) + G (u - y * I) := by
    intro u
    rcases abs_choice y with e | e
    · rw [e]
    · rw [e, add_comm]; congr 2 <;> push_cast <;> ring
  simp only [hs, hk, hG] at h
  exact h

/-! ### The circle -/

theorem summable_periodize {C : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ C * sLine t x)
    (x : ℝ) : Summable fun n : ℤ => f (x + n * (2 * π)) :=
  Summable.of_norm_bounded ((summable_sLine ht x).mul_left C) fun n => hb _

/-- A continuous function dominated by s has a continuous periodization. -/
theorem continuous_periodize {C : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ C * sLine t x) : Continuous (periodize f) := by
  have hc : 0 < π / (2 * t) := by positivity
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left h1 (sLine_pos ht 0)
  refine Continuous.quotient_lift (s := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2*π))) ?_ _
  rw [continuous_iff_continuousAt]
  intro x₀
  have h : ContinuousOn (fun x : ℝ => ∑' n : ℤ, f (x + n * (2 * π))) (Metric.ball x₀ 1) := by
    refine continuousOn_tsum (u := fun n : ℤ =>
      C * (Real.exp (π / (2 * t)) * sLine t (x₀ + n * (2 * π))))
      (fun n => (hf.comp (by fun_prop)).continuousOn)
      (((summable_sLine ht x₀).mul_left _).mul_left C) fun n x hx => ?_
    refine (hb _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have he : x + n * (2 * π) = x₀ + n * (2 * π) + (x - x₀) := by ring
    rw [he]
    refine (sLine_shift ht _ _).trans (mul_le_mul_of_nonneg_right ?_ (sLine_pos ht _).le)
    refine Real.exp_le_exp.2 ?_
    have : |x - x₀| ≤ 1 := by
      rw [← Real.dist_eq]
      exact (Metric.mem_ball.1 hx).le
    nlinarith
  exact h.continuousAt (Metric.ball_mem_nhds x₀ one_pos)

/-- Unfolding a convolution with a periodization. -/
theorem circ_unfold {f : ℝ → ℝ} (hf : Integrable f) (hp : Continuous (periodize f)) {F : Circ → ℂ}
    (hF : Continuous F) (x : ℝ) :
    ∫ v : Circ, (periodize f ((x : Circ) - v) : ℂ) * F v =
      ∫ u : ℝ, (f (x - u) : ℂ) * F (u : Circ) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ v, ‖F v‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range hF.norm).bddAbove
    exact ⟨B, fun v => hB ⟨v, rfl⟩⟩
  -- a real component
  have key : ∀ g : Circ → ℝ, BM g → ∫ v : Circ, periodize f ((x : Circ) - v) * g v =
      ∫ u : ℝ, f (x - u) * g (u : Circ) := by
    intro g hg
    have hg' : BM fun u : Circ => g ((x : Circ) - u) := by
      obtain ⟨N, hN⟩ := hg.bdd
      exact ⟨hg.meas.comp (measurable_id.const_sub _), N, fun y => hN _⟩
    have h := integral_periodize hf hp.measurable hg'
    rw [← integral_sub_left_eq_self (fun v : Circ => periodize f ((x : Circ) - v) * g v) volume
      (x : Circ), ← integral_sub_left_eq_self (fun u : ℝ => f (x - u) * g (u : Circ)) volume x]
    simp only [sub_sub_cancel]
    calc _ = ∫ u : Circ, g ((x : Circ) - u) * periodize f u :=
          integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
      _ = _ := h.trans (integral_congr_ae (Eventually.of_forall fun u => by
          simp only [AddCircle.coe_sub]; exact mul_comm _ _))
  have hre : BM fun v => (F v).re := ⟨(continuous_re.comp hF).measurable, B, fun v =>
    (abs_re_le_norm _).trans (hB v)⟩
  have him : BM fun v => (F v).im := ⟨(continuous_im.comp hF).measurable, B, fun v =>
    (abs_im_le_norm _).trans (hB v)⟩
  have i1 : Integrable fun v : Circ => (periodize f ((x : Circ) - v) : ℂ) * F v :=
    integrable_circ ((continuous_ofReal.comp (hp.comp (continuous_const.sub continuous_id))).mul hF)
  have i2 : Integrable fun u : ℝ => (f (x - u) : ℂ) * F (u : Circ) :=
    (hf.comp_sub_left x).ofReal.mul_bdd (c := B)
      (hF.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable (Eventually.of_forall fun u => hB _)
  refine Complex.ext ?_ ?_
  · rw [← reCLM_apply, ← reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ i1,
      ← ContinuousLinearMap.integral_comp_comm _ i2]
    simp only [reCLM_apply, re_ofReal_mul]
    exact key _ hre
  · rw [← imCLM_apply, ← imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ i1,
      ← ContinuousLinearMap.integral_comp_comm _ i2]
    simp only [imCLM_apply, im_ofReal_mul]
    exact key _ him

/-- A 2π-periodic function continuous on a closed strip is bounded there. -/
theorem periodic_bdd {G : ℂ → ℂ} (hp : ∀ w, G (w + 2 * π) = G w)
    (hc : ContinuousOn G {w | |w.im| ≤ t}) : ∃ M, ∀ w : ℂ, |w.im| ≤ t → ‖G w‖ ≤ M := by
  have hK : IsCompact (Icc (0:ℝ) (2 * π) ×ℂ Icc (-t) t) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono fun w hw => by
    exact abs_le.2 (mem_reProdIm.1 hw).2)
  refine ⟨M, fun w hw => ?_⟩
  have hper : Function.Periodic G (2 * π) := hp
  set n := ⌊w.re / (2 * π)⌋ with hn
  have h1 : G (w - n • (2 * π : ℂ)) = G w := hper.sub_zsmul_eq n
  rw [← h1]
  have h2p := Real.two_pi_pos
  have e : w - n • (2 * π : ℂ) = ((w.re - n * (2 * π) : ℝ) : ℂ) + w.im * I := by
    conv_lhs => rw [← re_add_im w]
    rw [zsmul_eq_mul]; push_cast; ring
  refine hM _ (mem_reProdIm.2 ⟨?_, ?_⟩)
  · rw [e]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    have h3 := Int.floor_le (w.re / (2 * π))
    have h4 := Int.lt_floor_add_one (w.re / (2 * π))
    rw [← hn, le_div_iff₀ h2p] at h3
    rw [← hn, div_lt_iff₀ h2p] at h4
    constructor <;> linarith
  · rw [e]
    simpa using abs_le.1 hw

/-- The restriction of a periodic function to a pair of horizontal lines, on the circle. -/
theorem exists_pair {G : ℂ → ℂ} (hp : ∀ w, G (w + 2 * π) = G w) {b : ℝ}
    (hc : ContinuousOn G {w | |w.im| ≤ |b|}) : ∃ F : Circ → ℂ, Continuous F ∧
      ∀ u : ℝ, F (u : Circ) = G (u + b * I) + G (u - b * I) := by
  have hcont : ∀ r : ℝ, |r| ≤ |b| → Continuous fun u : ℝ => G (u + r * I) := fun r hr =>
    hc.comp_continuous (by fun_prop) fun u => by simpa using hr
  have hm : ∀ u : ℝ, G (u - b * I) = G (u + ((-b : ℝ) : ℂ) * I) := fun u => by
    congr 1; push_cast; ring
  have hper : Function.Periodic (fun u : ℝ => G (u + b * I) + G (u - b * I)) (2 * π) := fun u => by
    have h1 := hp (u + b * I)
    have h2 := hp (u - b * I)
    simp only
    rw [show ((u + 2 * π : ℝ) : ℂ) + b * I = u + b * I + 2 * π by push_cast; ring,
      show ((u + 2 * π : ℝ) : ℂ) - b * I = u - b * I + 2 * π by push_cast; ring, h1, h2]
  refine ⟨hper.lift, ?_, fun u => hper.lift_coe u⟩
  refine Continuous.quotient_lift (s := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2*π))) ?_ _
  simp only [hm]
  exact (hcont b le_rfl).add (hcont (-b) (abs_neg b).le)

/-- (3.25) on the circle, for G holomorphic of period 2π in the strip and continuous up to
its edges.  Such a G is bounded. -/
theorem circ_shift (ht : 0 < t) {G : ℂ → ℂ} (hp : ∀ w, G (w + 2 * π) = G w)
    (hc : ContinuousOn G {w | |w.im| ≤ t}) (hd : DifferentiableOn ℂ G {w | |w.im| < t}) :
    ∃ F : Circ → ℂ, Continuous F ∧ (∀ u : ℝ, F (u : Circ) = G (u + t * I) + G (u - t * I)) ∧
      ∀ x : ℝ, ∫ v : Circ, (sCirc t ((x : Circ) - v) : ℂ) * F v = G x := by
  obtain ⟨M, hM⟩ := periodic_bdd hp hc
  obtain ⟨F, hF, hFu⟩ := exists_pair hp (b := t) (by rwa [abs_of_pos ht])
  refine ⟨F, hF, hFu, fun x => ?_⟩
  have h := circ_unfold (integrable_sLine ht) (continuous_sCirc ht) hF x
  change ∫ v : Circ, (periodize (sLine t) ((x : Circ) - v) : ℂ) * F v = _
  rw [h]
  simp only [hFu]
  exact strip_shift ht hc hd hM x

/-- The kernel of cosh(yk)/cosh(tk) on the circle. -/
def kC (t y : ℝ) : Circ → ℝ := periodize (kL t y)

theorem kL_abs_le (ht : 0 < t) (hy : |y| < t) (x : ℝ) :
    |kL t y x| ≤ 2 / Real.cos (π / (2*t) * y) * sLine t x := by
  rw [abs_of_pos (kL_pos ht hy x)]; exact kL_le ht hy x

theorem continuous_kC (ht : 0 < t) (hy : |y| < t) : Continuous (kC t y) :=
  continuous_periodize ht (continuous_kL ht hy) (kL_abs_le ht hy)

theorem kC_neg (t y : ℝ) (u : Circ) : kC t y (-u) = kC t y u := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change periodize (kL t y) ((-x : ℝ) : Circ) = periodize (kL t y) (x : Circ)
    rw [periodize_coe, periodize_coe, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← kL_neg]
    congr 1
    simp only [Equiv.neg_apply, Int.cast_neg]
    ring

theorem kC_le (ht : 0 < t) (hy : |y| < t) (u : Circ) :
    kC t y u ≤ 2 / Real.cos (π / (2*t) * y) * sCirc t u := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change periodize (kL t y) (x : Circ) ≤ _ * sCirc t (x : Circ)
    rw [periodize_coe, sCirc_coe, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun n => kL_le ht hy _)
      (summable_periodize ht (kL_abs_le ht hy) x) ((summable_sLine ht x).mul_left _)

theorem kC_ge (ht : 0 < t) (hy : |y| < t) (u : Circ) :
    2 * Real.cos (π / (2*t) * y) * sCirc t u ≤ kC t y u := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    change _ * sCirc t (x : Circ) ≤ periodize (kL t y) (x : Circ)
    rw [periodize_coe, sCirc_coe, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun n => kL_ge ht hy _) ((summable_sLine ht x).mul_left _)
      (summable_periodize ht (kL_abs_le ht hy) x)

theorem kC_pos (ht : 0 < t) (hy : |y| < t) (u : Circ) : 0 < kC t y u :=
  (mul_pos (mul_pos two_pos (cos_pos_of_lt ht hy)) (sCirc_pos ht u)).trans_le (kC_ge ht hy u)

/-- The coefficients cosh(yk)/cosh(tk) on the circle. -/
theorem fourier_kC (ht : 0 < t) (hy : |y| < t) (k : ℤ) :
    ∫ x : Circ, ek k x * (kC t y x : ℂ) = ((Real.cosh (y * k) / Real.cosh (t * k) : ℝ) : ℂ) := by
  have h := circ_unfold (integrable_kL ht hy) (continuous_kC ht hy) (continuous_ek k) 0
  have h1 : ∀ v : Circ, periodize (kL t y) (((0:ℝ) : Circ) - v) = kC t y v := fun v => by
    rw [← kC_neg, AddCircle.coe_zero, zero_sub]; rfl
  simp only [h1, zero_sub, kL_neg, ek_coe] at h
  have h2 := fourier_kL ht hy k
  rw [show (((k:ℝ)):ℂ) = (k:ℂ) by push_cast; rfl] at h2
  rw [← h2]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _))
    (h.trans (integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)))

/-- Shifts by ± iy with |y| < t on the circle. -/
theorem circ_shift_y (ht : 0 < t) (hy : |y| < t) {G : ℂ → ℂ} (hp : ∀ w, G (w + 2 * π) = G w)
    (hd : ∀ w : ℂ, |w.im| ≤ |y| → DifferentiableAt ℂ G w) :
    ∃ F E : Circ → ℂ, Continuous F ∧ Continuous E ∧
      (∀ u : ℝ, F (u : Circ) = G (u + y * I) + G (u - y * I)) ∧ (∀ u : ℝ, E (u : Circ) = G u) ∧
      ∀ x : ℝ, ∫ v : Circ, (sCirc t ((x : Circ) - v) : ℂ) * F v =
        ∫ v : Circ, (kC t y ((x : Circ) - v) : ℂ) * E v := by
  have hc : ContinuousOn G {w | |w.im| ≤ |y|} := fun w hw => (hd w hw).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := periodic_bdd hp hc
  obtain ⟨F, hF, hFu⟩ := exists_pair hp hc
  obtain ⟨E, hE, hEu⟩ := exists_pair (b := 0) hp (hc.mono fun w hw => by
    have h1 : |w.im| ≤ |(0:ℝ)| := hw
    rw [abs_zero] at h1
    exact h1.trans (abs_nonneg _))
  have hE2 : ∀ u : ℝ, E (u : Circ) / 2 = G u := fun u => by rw [hEu]; simp
  refine ⟨F, fun v => E v / 2, hF, hE.div_const 2, hFu, hE2, fun x => ?_⟩
  have h := circ_unfold (integrable_sLine ht) (continuous_sCirc ht) hF x
  have h' := circ_unfold (integrable_kL ht hy) (continuous_kC ht hy) (hE.div_const 2) x
  change ∫ v : Circ, (periodize (sLine t) ((x : Circ) - v) : ℂ) * F v =
    ∫ v : Circ, (periodize (kL t y) ((x : Circ) - v) : ℂ) * (E v / 2)
  rw [h, h']
  simp only [hFu, hE2]
  exact line_shift_y ht hy hd hM x

#print axioms circ_shift
#print axioms circ_shift_y
#print axioms fourier_kC
#print axioms kC_ge
#print axioms kC_le
#print axioms kL_le
#print axioms kL_ge
#print axioms fourier_kL
#print axioms line_shift_y
end XXZ.AnnalsGibbs.TBA
end
