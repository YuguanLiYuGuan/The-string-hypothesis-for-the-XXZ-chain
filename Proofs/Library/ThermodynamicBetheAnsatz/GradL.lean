import AnnalsGibbs.ClaudeTBAGradK
import AnnalsGibbs.ClaudeTBAPotL

/-!
(5.2) of 09_segments.tex at Δ = 1: the gradient of the potential and convergence in L^p on bounded sets, 1 ≤ p < 2.  The gradient
kernel (Re z, Im z)/|z|², z = w - w', is replaced by (Re z, Im z)/(|z|² + ε²).  The p-th power of the error is at most
ε^{1-p/2} |Re z|^{-b} |Im z|^{-b} with b = 1/2 + p/4 < 1, hence small in L¹ on bounded sets, uniformly in the source w'.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad

/-! ### The gradient of the potential -/

/-- ∂_x 𝓛(w,w') = Re(w-w')/|w-w'|², with the value zero at w' = ∞. -/
def dL₁ (w : ℂ) (p : OnePoint ℂ) : ℝ := p.elim 0 fun w' => (w - w').re / ‖w - w'‖ ^ 2

/-- ∂_u 𝓛(w,w') = Im(w-w')/|w-w'|², w = x + iu, with the value zero at w' = ∞. -/
def dL₂ (w : ℂ) (p : OnePoint ℂ) : ℝ := p.elim 0 fun w' => (w - w').im / ‖w - w'‖ ^ 2

/-- The integral of the kernel ∂_x 𝓛 at the point x + iu. -/
def gL₁ (μ : Measure (OnePoint ℂ)) (x u : ℝ) : ℝ := ∫ p, dL₁ (x + u * Complex.I) p ∂μ

/-- The integral of the kernel ∂_u 𝓛 at the point x + iu. -/
def gL₂ (μ : Measure (OnePoint ℂ)) (x u : ℝ) : ℝ := ∫ p, dL₂ (x + u * Complex.I) p ∂μ

namespace Grad

/-! ### Powers of the distance -/

/-- For b < 1 the function |s|^{-b} is integrable near zero. -/
theorem pow_unit {b : ℝ} (hb : b < 1) : ∫⁻ s in Icc (-1:ℝ) 1, ENNReal.ofReal (|s| ^ (-b)) ≠ ⊤ := by
  have h2 : IntervalIntegrable (fun s : ℝ => |s| ^ (-b)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -b) (by linarith)).congr ?_
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    change s ^ (-b) = |s| ^ (-b)
    rw [abs_of_pos hs.1]
  have h3 : IntervalIntegrable (fun s : ℝ => |s| ^ (-b)) volume (-1) 0 := by
    have := ((IntervalIntegrable.iff_comp_neg (by simp)).1 h2).symm
    simpa only [abs_neg, neg_zero] using this
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 (h3.trans h2)).lintegral_lt_top.ne

/-- The integral of |s|^{-b} over [-1,1]. -/
def Jb (b : ℝ) : ℝ≥0∞ := ∫⁻ s in Icc (-1:ℝ) 1, ENNReal.ofReal (|s| ^ (-b))

theorem meas_pw (b x' : ℝ) : Measurable fun x : ℝ => ENNReal.ofReal (|x - x'| ^ (-b)) :=
  ((continuous_abs.measurable.comp (measurable_id.sub_const x')).pow_const _).ennreal_ofReal

/-- The integral of |x-x'|^{-b} over an interval, uniformly in x'. -/
theorem pow_interval {b : ℝ} (hb0 : 0 ≤ b) (R x' : ℝ) :
    ∫⁻ x in Icc (-R) R, ENNReal.ofReal (|x - x'| ^ (-b)) ≤ Jb b + ENNReal.ofReal (2 * R) := by
  set F : ℝ → ℝ≥0∞ := (Icc (-1:ℝ) 1).indicator fun s => ENNReal.ofReal (|s| ^ (-b)) with hF
  have hm : Measurable F := by
    have h1 := meas_pw b 0
    simp only [sub_zero] at h1
    exact h1.indicator measurableSet_Icc
  have h1 : ∀ s : ℝ, ENNReal.ofReal (|s| ^ (-b)) ≤ F s + 1 := by
    intro s
    by_cases h : s ∈ Icc (-1:ℝ) 1
    · rw [hF, indicator_of_mem h]; exact le_self_add
    · refine le_trans ?_ le_add_self
      rw [← ENNReal.ofReal_one]
      have h2 : 1 < |s| := by
        by_contra h3
        exact h (abs_le.1 (not_lt.1 h3))
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos h2.le (by linarith))
  have hm' : Measurable fun x => F (x - x') := hm.comp (measurable_id.sub_const x')
  calc ∫⁻ x in Icc (-R) R, ENNReal.ofReal (|x - x'| ^ (-b)) ≤ ∫⁻ x in Icc (-R) R, (F (x - x') + 1) :=
        lintegral_mono fun x => h1 _
    _ = (∫⁻ x in Icc (-R) R, F (x - x')) + ENNReal.ofReal (2 * R) := by
        rw [lintegral_add_left hm', setLIntegral_one, Real.volume_Icc]
        congr 2; ring
    _ ≤ (∫⁻ s, F s) + ENNReal.ofReal (2 * R) := by
        have h2 : ∫⁻ x in Icc (-R) R, F (x - x') ≤ ∫⁻ s, F s :=
          (setLIntegral_le_lintegral _ _).trans_eq (lintegral_sub_right_eq_self F x')
        exact add_le_add h2 le_rfl
    _ = _ := by rw [hF, lintegral_indicator measurableSet_Icc]; rfl

/-- The integral of |x-x'|^{-b} |u-u'|^{-b} over a box, uniformly in (x',u'). -/
theorem pow_box {b : ℝ} (hb0 : 0 ≤ b) (R x' u' : ℝ) :
    ∫⁻ q, ENNReal.ofReal (|q.1 - x'| ^ (-b)) * ENNReal.ofReal (|q.2 - u'| ^ (-b)) ∂(box R) ≤
      (Jb b + ENNReal.ofReal (2 * R)) * (Jb b + ENNReal.ofReal (2 * R)) := by
  unfold box
  rw [lintegral_prod_mul (meas_pw b x').aemeasurable (meas_pw b u').aemeasurable]
  exact mul_le_mul' (pow_interval hb0 R x') (pow_interval hb0 R u')

/-- Almost every point of the box is on neither of the two lines through the source. -/
theorem box_off (R x' u' : ℝ) : ∀ᵐ q ∂(box R), q.1 ≠ x' ∧ q.2 ≠ u' := by
  unfold box
  have h1 : ∀ᵐ x : ℝ ∂(volume.restrict (Icc (-R) R)), x ≠ x' := ae_restrict_of_ae (Measure.ae_ne volume x')
  have h2 : ∀ᵐ x : ℝ ∂(volume.restrict (Icc (-R) R)), x ≠ u' := ae_restrict_of_ae (Measure.ae_ne volume u')
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with q a b using ⟨a, b⟩

/-! ### The gradient kernel and its regularization -/

/-- One component of the gradient kernel, given by a function ℓ with |ℓ(z)| ≤ |z|. -/
def dK (ℓ : ℂ → ℝ) (w : ℂ) (p : OnePoint ℂ) : ℝ := p.elim 0 fun w' => ℓ (w - w') / ‖w - w'‖ ^ 2

/-- The regularized gradient kernel. -/
def dKr (ℓ : ℂ → ℝ) (ε : ℝ) (w : ℂ) (p : OnePoint ℂ) : ℝ := p.elim 0 fun w' => ℓ (w - w') / (‖w - w'‖ ^ 2 + ε ^ 2)

/-- ε²/(d²+ε²) ≤ (ε/d)^s for 0 ≤ s ≤ 2. -/
theorem frac_le {ε d s : ℝ} (hε : 0 < ε) (hd : 0 < d) (h0 : 0 ≤ s) (h2 : s ≤ 2) : ε ^ 2 / (d ^ 2 + ε ^ 2) ≤ (ε / d) ^ s := by
  rcases le_total d ε with h | h
  · refine le_trans ?_ (Real.one_le_rpow ((one_le_div hd).2 h) h0)
    rw [div_le_one (by positivity)]
    nlinarith
  · have h3 : (ε / d) ^ (2:ℝ) ≤ (ε / d) ^ s :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hd).2 h) h2
    refine le_trans ?_ h3
    rw [Real.rpow_two, div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- The p-th power of the error of the regularized gradient kernel. -/
theorem grad_err {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) {ε : ℝ} (hε : 0 < ε) {ℓ : ℂ → ℝ} (hb : ∀ z, |ℓ z| ≤ ‖z‖) {z : ℂ}
    (h1 : z.re ≠ 0) (h2 : z.im ≠ 0) : ENNReal.ofReal |ℓ z / ‖z‖ ^ 2 - ℓ z / (‖z‖ ^ 2 + ε ^ 2)| ^ p ≤
      ENNReal.ofReal (ε ^ (1 - p/2)) * (ENNReal.ofReal (|z.re| ^ (-(1/2 + p/4))) * ENNReal.ofReal (|z.im| ^ (-(1/2 + p/4)))) := by
  have hp0 : 0 < p := by linarith
  have hz : 0 < ‖z‖ := norm_pos_iff.2 fun h => h1 (by rw [h]; rfl)
  have a1 := abs_pos.2 h1
  have a2 := abs_pos.2 h2
  set d := ‖z‖ with hd
  set m := ε ^ 2 / (d ^ 2 + ε ^ 2) with hm
  have m0 : 0 < m := by positivity
  have m1 : m ≤ 1 := by rw [hm, div_le_one (by positivity)]; nlinarith
  have e1 : |ℓ z / d ^ 2 - ℓ z / (d ^ 2 + ε ^ 2)| ≤ d⁻¹ * m := by
    have e : ℓ z / d ^ 2 - ℓ z / (d ^ 2 + ε ^ 2) = ℓ z * (d⁻¹ * d⁻¹ * m) := by
      rw [hm]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < d⁻¹ * d⁻¹ * m)]
    calc |ℓ z| * (d⁻¹ * d⁻¹ * m) ≤ d * (d⁻¹ * d⁻¹ * m) := by gcongr; exact hb z
      _ = d⁻¹ * m := by field_simp
  have e2 : m ^ p ≤ (ε / d) ^ (1 - p/2) := by
    refine le_trans ?_ (frac_le hε hz (by linarith) (by linarith))
    conv_rhs => rw [← Real.rpow_one (ε ^ 2 / (d ^ 2 + ε ^ 2))]
    exact Real.rpow_le_rpow_of_exponent_ge m0 m1 hp
  have e3 : |z.re| * |z.im| ≤ d ^ 2 := by
    have h3 : d ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [hd, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h3, ← sq_abs z.re, ← sq_abs z.im]
    nlinarith [sq_nonneg (|z.re| - |z.im|)]
  have e4 : (d⁻¹ * m) ^ p ≤ ε ^ (1 - p/2) * (|z.re| ^ (-(1/2 + p/4)) * |z.im| ^ (-(1/2 + p/4))) := by
    rw [Real.mul_rpow (by positivity) m0.le]
    calc d⁻¹ ^ p * m ^ p ≤ d⁻¹ ^ p * (ε / d) ^ (1 - p/2) := by gcongr
      _ = ε ^ (1 - p/2) * (d ^ 2) ^ (-(1/2 + p/4)) := by
          rw [Real.div_rpow hε.le hz.le, Real.inv_rpow hz.le, ← Real.rpow_natCast d 2, ← Real.rpow_mul hz.le,
            ← Real.rpow_neg hz.le, div_eq_mul_inv, ← Real.rpow_neg hz.le, mul_left_comm, ← Real.rpow_add hz]
          congr 2
          push_cast; ring
      _ ≤ ε ^ (1 - p/2) * (|z.re| * |z.im|) ^ (-(1/2 + p/4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) e3 (by linarith)
      _ = _ := by rw [Real.mul_rpow a1.le a2.le]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (abs_nonneg _) e1 hp0.le).trans e4)

theorem dKr_bound {ℓ : ℂ → ℝ} (hb : ∀ z, |ℓ z| ≤ ‖z‖) {ε : ℝ} (hε : 0 < ε) (w : ℂ) (p : OnePoint ℂ) :
    |dKr ℓ ε w p| ≤ 1 / (2 * ε) := by
  induction p using OnePoint.rec with
  | infty => simp only [dKr, OnePoint.elim_infty, abs_zero]; positivity
  | coe w' =>
    simp only [dKr, OnePoint.elim_some]
    have h0 := norm_nonneg (w - w')
    rw [abs_div, abs_of_pos (by positivity : 0 < ‖w - w'‖ ^ 2 + ε ^ 2), div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [hb (w - w'), sq_nonneg (‖w - w'‖ - ε)]

/-- The regularized gradient kernel is continuous on the sphere, with the value zero at infinity. -/
theorem dKr_cont {ℓ : ℂ → ℝ} (hc : Continuous ℓ) (hb : ∀ z, |ℓ z| ≤ ‖z‖) {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    Continuous (dKr ℓ ε w) := by
  unfold dKr
  rw [OnePoint.continuous_iff]
  constructor
  · simp only [OnePoint.elim_infty, OnePoint.elim_some]
    rw [coclosedCompact_eq_cocompact]
    have hn : Tendsto (fun w' : ℂ => ‖w - w'‖) (cocompact ℂ) atTop := by
      refine tendsto_atTop_mono (fun w' => ?_) (tendsto_atTop_add_const_right _ (-‖w‖) tendsto_norm_cocompact_atTop)
      have := norm_sub_norm_le w' w
      rw [norm_sub_rev] at this
      linarith
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hn)
    filter_upwards [hn.eventually_gt_atTop 0] with w' h0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖w - w'‖ ^ 2 + ε ^ 2)]
    change _ ≤ ‖w - w'‖⁻¹
    rw [div_le_iff₀ (by positivity)]
    have h1 := hb (w - w')
    have h2 : ‖w - w'‖⁻¹ * (‖w - w'‖ ^ 2 + ε ^ 2) = ‖w - w'‖ + ‖w - w'‖⁻¹ * ε ^ 2 := by field_simp
    rw [h2]
    have h3 : 0 ≤ ‖w - w'‖⁻¹ * ε ^ 2 := by positivity
    linarith
  · simp only [OnePoint.elim_some]
    exact (hc.comp (continuous_const.sub continuous_id)).div (by fun_prop) fun w' => by positivity

theorem dK_meas {ℓ : ℂ → ℝ} (hc : Continuous ℓ) : Measurable fun s : ℂ × OnePoint ℂ => dK ℓ s.1 s.2 := by
  have h1 : Measurable fun q : ℂ × ℂ => ℓ (q.1 - q.2) / ‖q.1 - q.2‖ ^ 2 :=
    (hc.measurable.comp (measurable_fst.sub measurable_snd)).div (by fun_prop)
  exact meas_elim₀ (f := fun w w' : ℂ => ℓ (w - w') / ‖w - w'‖ ^ 2) h1

theorem dKr_meas {ℓ : ℂ → ℝ} (hc : Continuous ℓ) (ε : ℝ) : Measurable fun s : ℂ × OnePoint ℂ => dKr ℓ ε s.1 s.2 := by
  have h1 : Measurable fun q : ℂ × ℂ => ℓ (q.1 - q.2) / (‖q.1 - q.2‖ ^ 2 + ε ^ 2) :=
    (hc.measurable.comp (measurable_fst.sub measurable_snd)).div (by fun_prop)
  exact meas_elim₀ (f := fun w w' : ℂ => ℓ (w - w') / (‖w - w'‖ ^ 2 + ε ^ 2)) h1

/-! ### The approximation on a box -/

/-- ε_n^s → 0 for s > 0, times a finite constant. -/
theorem eps_pow_lim {s : ℝ} (hs : 0 < s) (c : ℝ) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    Tendsto (fun n => ENNReal.ofReal (c * eps n ^ s) * C) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => c * eps n ^ s) atTop (𝓝 0) := by
    have h2 := (eps_lim.rpow_const (Or.inr hs.le) : Tendsto (fun n => eps n ^ s) atTop (𝓝 ((0:ℝ) ^ s)))
    rw [Real.zero_rpow hs.ne'] at h2
    simpa using h2.const_mul c
  have h3 := ENNReal.Tendsto.mul_const (b := C) (ENNReal.tendsto_ofReal h1) (Or.inr hC)
  rwa [ENNReal.ofReal_zero, zero_mul] at h3

theorem Jb_box_ne {b : ℝ} (hb : b < 1) (R : ℝ) : Jb b + ENNReal.ofReal (2 * R) ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨pow_unit hb, ENNReal.ofReal_ne_top⟩

/-- The gradient kernel is approximated by bounded kernels in L^p on a box, 1 ≤ p < 2. -/
theorem grad_appr {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) {ℓ : ℂ → ℝ} (hc : Continuous ℓ) (hb : ∀ z, |ℓ z| ≤ ‖z‖) (R : ℝ) :
    Appr (box R) p (fun q => dK ℓ (wL q)) (fun n q => dKr ℓ (eps n) (wL q)) (fun n => 1 / (2 * eps n))
      (fun n => ENNReal.ofReal (1 * eps n ^ (1 - p/2)) *
        ((Jb (1/2 + p/4) + ENNReal.ofReal (2 * R)) * (Jb (1/2 + p/4) + ENNReal.ofReal (2 * R)))) where
  meas := (dK_meas hc).comp ((wL_meas.comp measurable_fst).prodMk measurable_snd)
  measr n := (dKr_meas hc (eps n)).comp ((wL_meas.comp measurable_fst).prodMk measurable_snd)
  bdd n := ae_of_all _ fun q y => dKr_bound hb (eps_pos n) (wL q) y
  err n y := by
    induction y using OnePoint.rec with
    | infty => simp [dK, dKr, ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
    | coe w' =>
      calc ∫⁻ q, ENNReal.ofReal |dK ℓ (wL q) w' - dKr ℓ (eps n) (wL q) w'| ^ p ∂(box R)
          ≤ ∫⁻ q, ENNReal.ofReal (1 * eps n ^ (1 - p/2)) * (ENNReal.ofReal (|q.1 - w'.re| ^ (-(1/2 + p/4))) *
              ENNReal.ofReal (|q.2 - w'.im| ^ (-(1/2 + p/4)))) ∂(box R) := by
            refine lintegral_mono_ae ?_
            filter_upwards [box_off R w'.re w'.im] with q hq
            have e1 : (wL q - w').re = q.1 - w'.re := by rw [Complex.sub_re, wL_re]
            have e2 : (wL q - w').im = q.2 - w'.im := by rw [Complex.sub_im]; simp [wL]
            have h := grad_err hp hp2 (eps_pos n) hb (z := wL q - w') (by rw [e1]; exact sub_ne_zero.2 hq.1)
              (by rw [e2]; exact sub_ne_zero.2 hq.2)
            rwa [e1, e2, ← one_mul (eps n ^ (1 - p/2))] at h
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl (pow_box (by linarith) R w'.re w'.im)
  fin n := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (Jb_box_ne (by linarith) R) (Jb_box_ne (by linarith) R))
  lim := eps_pow_lim (by linarith) 1 (ENNReal.mul_ne_top (Jb_box_ne (by linarith) R) (Jb_box_ne (by linarith) R))

/-- The p-th power of the error 2 √(ε/|s|). -/
theorem log_err_pow {p ε s : ℝ} (hp : 0 ≤ p) (hε : 0 ≤ ε) : ENNReal.ofReal (2 * √(ε / |s|)) ^ p =
    ENNReal.ofReal (2 ^ p * ε ^ (p/2)) * ENNReal.ofReal (|s| ^ (-(p/2))) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    Real.div_rpow hε (abs_nonneg _), Real.rpow_neg (abs_nonneg _), show 1/2 * p = p/2 by ring]
  ring

/-- The logarithmic kernel is approximated by bounded kernels in L^p on a box, 1 ≤ p < 2. -/
theorem log_appr {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) (R : ℝ) :
    Appr (box R) p kL0 kLr (fun n => |Real.log ((1 + 2*R)/eps n + 1)|)
      (fun n => ENNReal.ofReal (2 ^ p * eps n ^ (p/2)) * ((Jb (p/2) + ENNReal.ofReal (2 * R)) * ENNReal.ofReal (2 * R))) where
  meas := kL0_meas
  measr := kLr_meas
  bdd := kLr_bound R
  err n y := by
    induction y using OnePoint.rec with
    | infty => simp [kL0, kLr, ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
    | coe w' =>
      calc ∫⁻ q, ENNReal.ofReal |kL0 q w' - kLr n q w'| ^ p ∂(box R)
          ≤ ∫⁻ q, ENNReal.ofReal (2 ^ p * eps n ^ (p/2)) * (ENNReal.ofReal (|q.1 - w'.re| ^ (-(p/2))) * 1) ∂(box R) := by
            refine lintegral_mono_ae ?_
            filter_upwards [box_off R w'.re w'.im] with q hq
            rw [mul_one, ← log_err_pow (by linarith) (eps_pos n).le]
            refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by linarith)
            have := ker_sub_kerR (eps_pos n).le (w := wL q) (w' := w') (by rw [wL_re]; exact hq.1)
            rwa [wL_re] at this
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine mul_le_mul' le_rfl ?_
            unfold box
            rw [lintegral_prod_mul (meas_pw (p/2) w'.re).aemeasurable aemeasurable_const, lintegral_const, one_mul,
              Measure.restrict_apply_univ, Real.volume_Icc]
            refine mul_le_mul' (pow_interval (by linarith) R w'.re) (le_of_eq ?_)
            congr 1; ring
  fin n := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (Jb_box_ne (by linarith) R) ENNReal.ofReal_ne_top)
  lim := eps_pow_lim (by linarith) _ (ENNReal.mul_ne_top (Jb_box_ne (by linarith) R) ENNReal.ofReal_ne_top)

/-! ### Convergence in L^p -/

/-- Weak convergence on the sphere implies L^p convergence of the integrals of kernels with continuous approximations. -/
theorem sph_tendsto {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsFiniteMeasure lam] {p : ℝ} (hp : 1 ≤ p)
    {m : ℕ → FiniteMeasure (OnePoint ℂ)} {m₀ : FiniteMeasure (OnePoint ℂ)} (h : Tendsto m atTop (𝓝 m₀))
    {k : X → OnePoint ℂ → ℝ} {kr : ℕ → X → OnePoint ℂ → ℝ} {B : ℕ → ℝ} {η : ℕ → ℝ≥0∞} (ha : Appr lam p k kr B η)
    (hc : ∀ n x, Continuous (kr n x)) :
    Tendsto (fun L => ∫⁻ x, ENNReal.ofReal |∫ y, k x y ∂(m L : Measure (OnePoint ℂ)) -
      ∫ y, k x y ∂(m₀ : Measure (OnePoint ℂ))| ^ p ∂lam) atTop (𝓝 0) := by
  have hmass : Tendsto (fun L => (m L).mass) atTop (𝓝 m₀.mass) := h.mass
  obtain ⟨C, hC⟩ := hmass.bddAbove_range
  have h1 : ∀ L, (m L : Measure (OnePoint ℂ)) univ ≤ ((C ⊔ m₀.mass : NNReal) : ℝ≥0∞) := fun L => by
    rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 ((hC (mem_range_self L)).trans le_sup_left)
  have h2 : (m₀ : Measure (OnePoint ℂ)) univ ≤ ((C ⊔ m₀.mass : NNReal) : ℝ≥0∞) := by
    rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 le_sup_right
  exact ha.tendsto hp ENNReal.coe_ne_top h1 h2 fun n => ae_of_all _ fun x =>
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h) (BoundedContinuousFunction.mkOfCompact ⟨kr n x, hc n x⟩)

/-! ### Kernels that are in L^p on boxes uniformly in the source -/

/-- The kernel k is in L^p(bx R) for all 1 ≤ p < 2 and all R, uniformly in the source. -/
structure Unif {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (bx : ℝ → Measure X) (k : X → Y → ℝ) : Prop where
  meas : Measurable fun s : X × Y => k s.1 s.2
  unif : ∀ p : ℝ, 1 ≤ p → p < 2 → ∀ R : ℝ, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ y, ∫⁻ x, ENNReal.ofReal |k x y| ^ p ∂(bx R) ≤ M

section UnifS
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {bx : ℝ → Measure X} [∀ R, IsFiniteMeasure (bx R)] {k : X → Y → ℝ}

theorem Unif.int_box (h : Unif bx k) (ν : Measure Y) [IsFiniteMeasure ν] (R : ℝ) : ∀ᵐ x ∂(bx R), Integrable (k x) ν := by
  obtain ⟨M, hM, hM'⟩ := h.unif 1 le_rfl one_lt_two R
  exact int_ae le_rfl h.meas hM hM' ν

theorem Unif.pot_ne (h : Unif bx k) (ν : Measure Y) [IsFiniteMeasure ν] {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) (R : ℝ) :
    ∫⁻ x, ENNReal.ofReal |∫ y, k x y ∂ν| ^ p ∂(bx R) ≠ ⊤ := by
  obtain ⟨M, hM, hM'⟩ := h.unif p hp hp2 R
  exact ne_top_of_le_ne_top (pot_Lp_ne hp hM) (pot_Lp hp h.meas hM' ν)

theorem Unif.pot_meas (h : Unif bx k) (ν : Measure Y) [IsFiniteMeasure ν] : Measurable fun x => ∫ y, k x y ∂ν := meas_pot h.meas ν

end UnifS

theorem box_eq (R : ℝ) : box R = (volume : Measure (ℝ × ℝ)).restrict (Icc (-R) R ×ˢ Icc (-R) R) := by
  unfold box
  rw [Measure.prod_restrict]
  rfl

/-- A property that holds almost everywhere on all boxes holds almost everywhere on the plane. -/
theorem ae_of_box {P : ℝ × ℝ → Prop} (h : ∀ n : ℕ, ∀ᵐ q ∂(box n), P q) : ∀ᵐ q : ℝ × ℝ, P q := by
  have h1 : ∀ n : ℕ, ∀ᵐ q : ℝ × ℝ, q ∈ Icc (-(n:ℝ)) n ×ˢ Icc (-(n:ℝ)) n → P q := fun n => by
    have h2 := h n
    rw [box_eq] at h2
    exact (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).1 h2
  filter_upwards [ae_all_iff.2 h1] with q hq
  obtain ⟨n, hn⟩ := exists_nat_ge (max |q.1| |q.2|)
  exact hq n ⟨abs_le.1 ((le_max_left _ _).trans hn), abs_le.1 ((le_max_right _ _).trans hn)⟩

/-- A converging sequence in the plane is bounded. -/
theorem trans_bdd {a : ℕ → ℝ × ℝ} {a₀ : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    ∃ A : ℝ, (∀ L, |(a L).1| ≤ A ∧ |(a L).2| ≤ A) ∧ |a₀.1| ≤ A ∧ |a₀.2| ≤ A := by
  obtain ⟨C, hC⟩ := (ha.norm).bddAbove_range
  have h1 : ∀ b : ℝ × ℝ, ‖b‖ ≤ C ⊔ ‖a₀‖ → |b.1| ≤ C ⊔ ‖a₀‖ ∧ |b.2| ≤ C ⊔ ‖a₀‖ := fun b hb =>
    ⟨(norm_fst_le b).trans hb, (norm_snd_le b).trans hb⟩
  exact ⟨C ⊔ ‖a₀‖, fun L => h1 _ ((hC (mem_range_self L)).trans le_sup_left), h1 _ le_sup_right⟩

/-- L^p convergence on all boxes implies L^p convergence along converging translations. -/
theorem box_trans {p : ℝ} (hp : 1 ≤ p) {f : ℕ → ℝ × ℝ → ℝ} {f₀ : ℝ × ℝ → ℝ} (hf : ∀ L, Measurable (f L)) (hf₀ : Measurable f₀)
    (h : ∀ L R, ∫⁻ q, ENNReal.ofReal |f L q| ^ p ∂(box R) ≠ ⊤) (h₀ : ∀ R, ∫⁻ q, ENNReal.ofReal |f₀ q| ^ p ∂(box R) ≠ ⊤)
    (hl : ∀ R, Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |f L q - f₀ q| ^ p ∂(box R)) atTop (𝓝 0))
    {a : ℕ → ℝ × ℝ} {a₀ : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (R : ℝ) :
    Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |f L (q + a L) - f₀ (q + a₀)| ^ p ∂(box R)) atTop (𝓝 0) := by
  obtain ⟨A, h1, h2⟩ := trans_bdd ha
  have hm : ∀ r : ℝ, MeasurableSet (Icc (-r) r ×ˢ Icc (-r) r : Set (ℝ × ℝ)) := fun r => measurableSet_Icc.prod measurableSet_Icc
  have key : ∀ b : ℝ × ℝ, |b.1| ≤ A ∧ |b.2| ≤ A → ∀ q ∈ Icc (-R) R ×ˢ Icc (-R) R,
      b + q ∈ Icc (-(R + A)) (R + A) ×ˢ Icc (-(R + A)) (R + A) := by
    intro b hb q hq
    have a1 := abs_le.1 hb.1
    have a2 := abs_le.1 hb.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change -(R + A) ≤ b.1 + q.1; linarith [hq.1.1]
    · change b.1 + q.1 ≤ R + A; linarith [hq.1.2]
    · change -(R + A) ≤ b.2 + q.2; linarith [hq.2.1]
    · change b.2 + q.2 ≤ R + A; linarith [hq.2.2]
  have h3 := trans_tendsto (μ := (volume : Measure (ℝ × ℝ))) hp hf hf₀ (hm R) (hm (R + A))
    (fun L => by rw [← box_eq]; exact h L _) (by rw [← box_eq]; exact h₀ _) (by rw [← box_eq]; exact hl _) ha
    (fun L => key _ (h1 L)) (key _ h2)
  rw [box_eq]
  simpa only [add_comm] using h3

/-! ### The three kernels of the plane -/

theorem wL_eq (q : ℝ × ℝ) : wL q = (q.1 : ℂ) + q.2 * Complex.I := rfl

theorem re_le (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
theorem im_le (z : ℂ) : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z

theorem unif_log : Unif box fun q => LogQuad.kerInf (wL q) :=
  ⟨kL0_meas, fun _ hp hp2 R => (log_appr hp hp2 R).unif hp⟩

theorem unif_dK {ℓ : ℂ → ℝ} (hc : Continuous ℓ) (hb : ∀ z, |ℓ z| ≤ ‖z‖) : Unif box fun q => dK ℓ (wL q) :=
  ⟨(dK_meas hc).comp ((wL_meas.comp measurable_fst).prodMk measurable_snd), fun _ hp hp2 R => (grad_appr hp hp2 hc hb R).unif hp⟩

theorem unif_dL₁ : Unif box fun q => dL₁ (wL q) := unif_dK Complex.continuous_re re_le
theorem unif_dL₂ : Unif box fun q => dL₂ (wL q) := unif_dK Complex.continuous_im im_le

section Conv
variable {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) {m : ℕ → FiniteMeasure (OnePoint ℂ)} {m₀ : FiniteMeasure (OnePoint ℂ)}
  (h : Tendsto m atTop (𝓝 m₀))
include hp hp2 h

theorem log_tendsto (R : ℝ) : Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |Axis.VL (m L) q.1 q.2 - Axis.VL m₀ q.1 q.2| ^ p ∂(box R))
    atTop (𝓝 0) :=
  sph_tendsto hp h (log_appr hp hp2 R) fun n q => kerR_cont (eps_pos n) (wL q)

theorem dL₁_tendsto (R : ℝ) : Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gL₁ (m L) q.1 q.2 - gL₁ m₀ q.1 q.2| ^ p ∂(box R))
    atTop (𝓝 0) :=
  sph_tendsto hp h (grad_appr hp hp2 Complex.continuous_re re_le R) fun n q =>
    dKr_cont Complex.continuous_re re_le (eps_pos n) (wL q)

theorem dL₂_tendsto (R : ℝ) : Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gL₂ (m L) q.1 q.2 - gL₂ m₀ q.1 q.2| ^ p ∂(box R))
    atTop (𝓝 0) :=
  sph_tendsto hp h (grad_appr hp hp2 Complex.continuous_im im_le R) fun n q =>
    dKr_cont Complex.continuous_im im_le (eps_pos n) (wL q)

end Conv
end Grad

/-- **(5.2) at Δ = 1, convergence in W^{1,p}_loc.**  Weak convergence on the sphere implies that the potentials and both
components of their gradients converge in L^p on every box, 1 ≤ p < 2, also along converging translations. -/
theorem grad_line {m : ℕ → FiniteMeasure (OnePoint ℂ)} {m₀ : FiniteMeasure (OnePoint ℂ)} (h : Tendsto m atTop (𝓝 m₀))
    {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) {a : ℕ → ℝ × ℝ} {a₀ : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (R : ℝ) :
    Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |Axis.VL (m L) (q + a L).1 (q + a L).2 - Axis.VL m₀ (q + a₀).1 (q + a₀).2| ^ p
        ∂(box R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gL₁ (m L) (q + a L).1 (q + a L).2 - gL₁ m₀ (q + a₀).1 (q + a₀).2| ^ p
        ∂(box R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gL₂ (m L) (q + a L).1 (q + a L).2 - gL₂ m₀ (q + a₀).1 (q + a₀).2| ^ p
        ∂(box R)) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Grad.box_trans hp (f := fun L q => Axis.VL (m L) q.1 q.2) (f₀ := fun q => Axis.VL m₀ q.1 q.2)
      (fun L => Grad.unif_log.pot_meas _) (Grad.unif_log.pot_meas _) (fun L R => Grad.unif_log.pot_ne _ hp hp2 R)
      (Grad.unif_log.pot_ne _ hp hp2) (Grad.log_tendsto hp hp2 h) ha R
  · exact Grad.box_trans hp (f := fun L q => gL₁ (m L) q.1 q.2) (f₀ := fun q => gL₁ m₀ q.1 q.2)
      (fun L => Grad.unif_dL₁.pot_meas _) (Grad.unif_dL₁.pot_meas _) (fun L R => Grad.unif_dL₁.pot_ne _ hp hp2 R)
      (Grad.unif_dL₁.pot_ne _ hp hp2) (Grad.dL₁_tendsto hp hp2 h) ha R
  · exact Grad.box_trans hp (f := fun L q => gL₂ (m L) q.1 q.2) (f₀ := fun q => gL₂ m₀ q.1 q.2)
      (fun L => Grad.unif_dL₂.pot_meas _) (Grad.unif_dL₂.pot_meas _) (fun L R => Grad.unif_dL₂.pot_ne _ hp hp2 R)
      (Grad.unif_dL₂.pot_ne _ hp hp2) (Grad.dL₂_tendsto hp hp2 h) ha R

/-- At almost every point the integrals of the logarithmic kernel and of both components of its gradient converge absolutely. -/
theorem int_line (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] : ∀ᵐ q : ℝ × ℝ,
    Integrable (LogQuad.kerInf (q.1 + q.2 * Complex.I)) μ ∧ Integrable (dL₁ (q.1 + q.2 * Complex.I)) μ ∧
      Integrable (dL₂ (q.1 + q.2 * Complex.I)) μ := by
  refine Grad.ae_of_box fun n => ?_
  filter_upwards [Grad.unif_log.int_box μ n, Grad.unif_dL₁.int_box μ n, Grad.unif_dL₂.int_box μ n] with q h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The potential and both components of its gradient are in L^p on every box, 1 ≤ p < 2. -/
theorem memLp_line (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) (R : ℝ) :
    ∫⁻ q, ENNReal.ofReal |Axis.VL μ q.1 q.2| ^ p ∂(box R) < ⊤ ∧ ∫⁻ q, ENNReal.ofReal |gL₁ μ q.1 q.2| ^ p ∂(box R) < ⊤ ∧
      ∫⁻ q, ENNReal.ofReal |gL₂ μ q.1 q.2| ^ p ∂(box R) < ⊤ :=
  ⟨(Grad.unif_log.pot_ne μ hp hp2 R).lt_top, (Grad.unif_dL₁.pot_ne μ hp hp2 R).lt_top, (Grad.unif_dL₂.pot_ne μ hp hp2 R).lt_top⟩

#print axioms grad_line
#print axioms int_line
#print axioms memLp_line

end XXZ.AnnalsGibbs.TBA.Lim
