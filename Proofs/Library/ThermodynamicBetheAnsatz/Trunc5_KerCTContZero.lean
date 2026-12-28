import AnnalsGibbs.ClaudeTBATrunc4
import AnnalsGibbs.ClaudeTBAPlC

/-!
The truncated kernels of (5.1) (13b_precision.tex:219-227) for φ(w) = w/2, sin(w/2), sinh(w/2).  In the plane log|w-w'| is
replaced by log max(|w-w'|, r).  On the cylinder let z be the representative of w-w' with |Re z| ≤ π (for sinh with |Im z| ≤ π).
Then log|φ(z)| = log|z| + log|φ(z)/z|, where the second term is harmonic, and only log|z| is replaced by log max(|z|, r),
0 < r < π.  In all three cases the truncated kernel is the circular mean of the kernel and is continuous on the plane times the
sphere, in the coordinate w' or e^{iw'} of the sources.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Real (circleAverage circleAverage_mono circleAverage_const circleAverage_fun_add circleAverage_mono_on_of_le_circle
  circleAverage_congr_codiscreteWithin circleAverage_fun_sum circleAverage_fun_sub)
open Seg (lg)
open Axis Lim
open scoped LogQuad

/-! ### The logarithm at infinity -/

/-- (1+|ζ|)⁻¹ on the sphere, zero at infinity. -/
def psi (p : OnePoint ℂ) : ℝ := p.elim 0 fun w => (1 + ‖w‖)⁻¹

theorem psi_cont : Continuous psi := by
  unfold psi
  rw [OnePoint.continuous_iff]
  constructor
  · simp only [OnePoint.elim_infty, OnePoint.elim_some]
    rw [coclosedCompact_eq_cocompact]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_norm_cocompact_atTop)
  · simp only [OnePoint.elim_some]
    exact (by fun_prop : Continuous fun w : ℂ => 1 + ‖w‖).inv₀ fun w => by positivity

/-- If m(t,ζ) differs from 1+|ζ| at most by C(t), then log(m(t,ζ)/(1+|ζ|)) tends to 0 as ζ → ∞, uniformly near t₀. -/
theorem elim_cont {T : Type*} [TopologicalSpace T] {m : T → ℂ → ℝ} {C : T → ℝ} {t₀ : T} (hC : ContinuousAt C t₀)
    (hm : ∀ t ζ, |m t ζ - (1 + ‖ζ‖)| ≤ C t) :
    ContinuousAt (fun q : T × OnePoint ℂ => q.2.elim 0 fun ζ => Real.log (m q.1 ζ / (1 + ‖ζ‖))) (t₀, OnePoint.infty) := by
  let g : T × OnePoint ℂ → ℝ := fun q => q.2.elim 1 fun ζ => m q.1 ζ / (1 + ‖ζ‖)
  have h1 : ∀ q : T × OnePoint ℂ, |g q - 1| ≤ C q.1 * psi q.2 := by
    rintro ⟨t, p⟩
    induction p using OnePoint.rec with
    | infty => simp [g, psi]
    | coe ζ =>
      have h2 : 0 < 1 + ‖ζ‖ := by positivity
      have h3 : m t ζ / (1 + ‖ζ‖) - 1 = (m t ζ - (1 + ‖ζ‖)) * (1 + ‖ζ‖)⁻¹ := by field_simp
      change |m t ζ / (1 + ‖ζ‖) - 1| ≤ C t * (1 + ‖ζ‖)⁻¹
      rw [h3, abs_mul, abs_of_pos (inv_pos.2 h2)]
      exact mul_le_mul_of_nonneg_right (hm t ζ) (inv_pos.2 h2).le
  have h2 : Tendsto (fun q : T × OnePoint ℂ => C q.1 * psi q.2) (𝓝 (t₀, OnePoint.infty)) (𝓝 0) := by
    have h3 : ContinuousAt (fun q : T × OnePoint ℂ => C q.1 * psi q.2) (t₀, OnePoint.infty) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (t₀, (OnePoint.infty : OnePoint ℂ))) hC continuousAt_fst).mul
        (psi_cont.comp continuous_snd).continuousAt
    have h4 : C t₀ * psi OnePoint.infty = 0 := by simp [psi]
    rw [← h4]; exact h3
  have h3 : Tendsto g (𝓝 (t₀, OnePoint.infty)) (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h1 h2)
  have h4 : (fun q : T × OnePoint ℂ => q.2.elim 0 fun ζ => Real.log (m q.1 ζ / (1 + ‖ζ‖))) = fun q => Real.log (g q) := by
    funext q
    obtain ⟨t, p⟩ := q
    induction p using OnePoint.rec with
    | infty => simp [g]
    | coe ζ => rfl
  rw [h4]
  have h5 := (Real.continuousAt_log one_ne_zero).tendsto.comp h3
  have h6 : g (t₀, OnePoint.infty) = 1 := rfl
  change Tendsto _ _ (𝓝 (Real.log (g (t₀, OnePoint.infty))))
  rw [h6]
  exact h5

/-- Continuity at a finite point of the sphere may be checked in the plane. -/
theorem cont_coe {T : Type*} [TopologicalSpace T] {f : T × OnePoint ℂ → ℝ} {t₀ : T} {ζ₀ : ℂ}
    (h : ContinuousAt (fun q : T × ℂ => f (q.1, (q.2 : OnePoint ℂ))) (t₀, ζ₀)) : ContinuousAt f (t₀, (ζ₀ : OnePoint ℂ)) := by
  have h1 : Topology.IsOpenEmbedding (Prod.map (id : T → T) ((↑) : ℂ → OnePoint ℂ)) :=
    Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  exact (h1.continuousAt_iff (g := f) (x := (t₀, ζ₀))).1 h

/-! ### φ(w) = w/2 -/

/-- The truncated kernel for φ(w) = w/2: log|w-w'| is replaced by log max(|w-w'|, r). -/
def kerLT (r : ℝ) (w : ℂ) (p : OnePoint ℂ) : ℝ :=
  p.elim 0 fun w' => Real.log (max ‖w - w'‖ r / 2) - Real.log ((1 + ‖w'‖) / 2)

theorem kerLT_cont {r : ℝ} (hr : 0 < r) : Continuous fun q : ℂ × OnePoint ℂ => kerLT r q.1 q.2 := by
  have h0 : ∀ w w' : ℂ, 0 < max ‖w - w'‖ r := fun w w' => lt_max_of_lt_right hr
  refine continuous_iff_continuousAt.2 fun ⟨w₀, p⟩ => ?_
  induction p using OnePoint.rec with
  | infty =>
    have h1 : (fun q : ℂ × OnePoint ℂ => kerLT r q.1 q.2) =
        fun q => q.2.elim 0 fun ζ => Real.log (max ‖q.1 - ζ‖ r / (1 + ‖ζ‖)) := by
      funext q
      obtain ⟨w, p⟩ := q
      induction p using OnePoint.rec with
      | infty => rfl
      | coe ζ =>
        have h3 : 0 < 1 + ‖ζ‖ := by positivity
        change Real.log (max ‖w - ζ‖ r / 2) - Real.log ((1 + ‖ζ‖) / 2) = Real.log (max ‖w - ζ‖ r / (1 + ‖ζ‖))
        rw [Real.log_div (h0 w ζ).ne' two_ne_zero, Real.log_div h3.ne' two_ne_zero, Real.log_div (h0 w ζ).ne' h3.ne']
        ring
    rw [h1]
    refine elim_cont (m := fun w ζ => max ‖w - ζ‖ r) (C := fun w => 1 + ‖w‖ + r) (by fun_prop) fun w ζ => ?_
    have h3 := norm_sub_le w ζ
    have h4 : ‖ζ‖ - ‖w‖ ≤ ‖w - ζ‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have h5 := norm_nonneg w
    have h6 := norm_nonneg ζ
    rw [abs_le]
    constructor
    · linarith [le_max_left ‖w - ζ‖ r]
    · have h7 : max ‖w - ζ‖ r ≤ ‖w‖ + ‖ζ‖ + r := max_le (by linarith) (by linarith)
      linarith
  | coe w' =>
    refine cont_coe ?_
    change ContinuousAt (fun q : ℂ × ℂ => Real.log (max ‖q.1 - q.2‖ r / 2) - Real.log ((1 + ‖q.2‖) / 2)) (w₀, w')
    have h1 : ContinuousAt (fun q : ℂ × ℂ => max ‖q.1 - q.2‖ r / 2) (w₀, w') := by fun_prop
    have h2 : ContinuousAt (fun q : ℂ × ℂ => (1 + ‖q.2‖) / 2) (w₀, w') := by fun_prop
    exact (h1.log (div_pos (h0 _ _) two_pos).ne').sub (h2.log (by positivity))

/-- **The kernel for φ(w) = w/2** and its truncation at every radius. -/
theorem logKer_line {r₁ : ℝ} (hr₁ : 0 < r₁) : LogKer (fun p : OnePoint ℂ => p) LogQuad.kerInf kerLT kerLT r₁ where
  mzeta := measurable_id
  pos := hr₁
  meas := meas_elim₀ (f := LogQuad.ker) LogQuad.measurable_ker
  bdd := fun R => by
    refine ⟨max (Real.log (1 + |R|)) (Real.log 2), fun w hw p => ?_⟩
    have hR : ‖w‖ ≤ |R| := hw.trans (le_abs_self R)
    induction p using OnePoint.rec with
    | infty => exact le_max_of_le_right (Real.log_nonneg one_le_two)
    | coe w' =>
      change Real.log ‖(w - w') / 2‖ - Real.log ((1 + ‖w'‖) / 2) ≤ _
      have h3 : 0 < 1 + ‖w'‖ := by positivity
      rw [Real.log_div h3.ne' two_ne_zero]
      by_cases h : w = w'
      · have h4 : 0 ≤ Real.log (1 + ‖w'‖) := Real.log_nonneg (by linarith [norm_nonneg w'])
        rw [h, sub_self, zero_div, norm_zero, Real.log_zero]
        refine le_max_of_le_right ?_
        linarith
      · have h4 : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
        refine le_max_of_le_left ?_
        rw [norm_div, Complex.norm_ofNat, Real.log_div h4.ne' two_ne_zero]
        have h5 : ‖w - w'‖ ≤ (1 + |R|) * (1 + ‖w'‖) := by
          have := norm_sub_le w w'
          nlinarith [norm_nonneg w', abs_nonneg R]
        have h6 := Real.log_le_log h4 h5
        rw [Real.log_mul (by positivity) h3.ne'] at h6
        linarith
  int := fun r h0 _ w p => by
    induction p using OnePoint.rec with
    | infty => exact circleIntegrable_const 0 w r
    | coe w' => exact (log_circ_int (f := fun z => (z - w') / 2) h0 fun z _ => by fun_prop).fun_sub (circleIntegrable_const _ w r)
  mean := fun r h0 _ w p => by
    induction p using OnePoint.rec with
    | infty => exact circleAverage_const 0 w r
    | coe w' =>
      change circleAverage (fun z => Real.log ‖(z - w') / 2‖ - Real.log ((1 + ‖w'‖) / 2)) w r =
        Real.log (max ‖w - w'‖ r / 2) - Real.log ((1 + ‖w'‖) / 2)
      rw [circleAverage_fun_sub (log_circ_int (f := fun z => (z - w') / 2) h0 fun z _ => by fun_prop)
          (circleIntegrable_const _ w r), circleAverage_const,
        mean_factor (f := fun z => (z - w') / 2) (g := fun _ => 1 / 2) (a := w') h0 (fun z => by ring)
          (fun z _ => analyticAt_const) (fun z _ => by norm_num), Real.log_div (lt_max_of_lt_right h0).ne' two_ne_zero]
      norm_num
      rw [one_div, Real.log_inv]
      ring
  onSphere := fun _ _ _ => rfl
  cont := fun r h0 _ => kerLT_cont h0
  lip := fun r r' h0 h _ w p => by
    induction p using OnePoint.rec with
    | infty =>
      refine ⟨le_rfl, ?_⟩
      change (0:ℝ) ≤ 0 + Real.log (r / r')
      rw [zero_add]; exact Real.log_nonneg ((one_le_div h0).2 h)
    | coe w' =>
      have h1 := log_max_lip (d := ‖w - w'‖) h0 h
      change Real.log (max ‖w - w'‖ r' / 2) - _ ≤ Real.log (max ‖w - w'‖ r / 2) - _ ∧
        Real.log (max ‖w - w'‖ r / 2) - _ ≤ Real.log (max ‖w - w'‖ r' / 2) - _ + _
      rw [Real.log_div (lt_max_of_lt_right h0).ne' two_ne_zero, Real.log_div (lt_max_of_lt_right (h0.trans_le h)).ne' two_ne_zero]
      constructor <;> linarith [h1.1, h1.2]

/-! ### φ(w) = sin(w/2) -/

/-- The representative in (-π, π]. -/
def rep (x : Circ) : ℝ := (AddCircle.equivIoc (2 * π) (-π) x : ℝ)

theorem rep_coe (x : Circ) : ((rep x : ℝ) : Circ) = x := AddCircle.coe_equivIoc

theorem rep_abs (x : Circ) : |rep x| ≤ π := by
  have h := (AddCircle.equivIoc (2 * π) (-π) x).2
  exact abs_le.2 ⟨h.1.le, by have := h.2; unfold rep; linarith⟩

theorem rep_eq (x : ℝ) : ∃ k : ℤ, rep (x : Circ) = x + 2 * π * k := by
  have h1 : ((rep (x : Circ) - x : ℝ) : Circ) = 0 := by rw [AddCircle.coe_sub, rep_coe, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * π)).1 h1
  rw [zsmul_eq_mul] at hk
  exact ⟨k, by linarith⟩

/-- The truncated log|sin(z/2)|, z = x + iu with |x| ≤ π: log max(|z|, r) + log|sin(z/2)/z|. -/
def UT (r : ℝ) (x : Circ) (u : ℝ) : ℝ :=
  Real.log (max ‖(rep x : ℂ) + u * Complex.I‖ r) + Real.log ‖sg ((rep x : ℂ) + u * Complex.I)‖

theorem UCirc_log (z : ℂ) : UCirc (z.re : Circ) z.im = Real.log ‖Complex.sin (z / 2)‖ := by
  rw [UCirc_coe]
  unfold USin
  rw [Complex.re_add_im]

/-- The truncated logarithm is the circular mean of log|sin(·/2)|. -/
theorem UT_eq {r : ℝ} (h0 : 0 < r) (h1 : r < π) (z : ℂ) : UT r (z.re : Circ) z.im = mS r z := by
  obtain ⟨k, hk⟩ := rep_eq z.re
  have h2 : (rep (z.re : Circ) : ℂ) + z.im * Complex.I = z + ((2 * π * k : ℝ) : ℂ) := by
    rw [hk]; apply Complex.ext <;> simp
  have h3 := rep_abs (z.re : Circ)
  unfold UT
  rw [h2, ← mS_eq h0, mS_add]
  rw [← h2]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_self, add_zero]
  linarith

theorem UT_cont {r : ℝ} (h0 : 0 < r) (h1 : r < π) : Continuous fun q : Circ × ℝ => UT r q.1 q.2 := by
  have hq : IsOpenQuotientMap (Prod.map (QuotientAddGroup.mk : ℝ → Circ) (id : ℝ → ℝ)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
  refine hq.continuous_comp_iff.1 ?_
  have h2 : (fun q : Circ × ℝ => UT r q.1 q.2) ∘ Prod.map (QuotientAddGroup.mk : ℝ → Circ) (id : ℝ → ℝ) =
      fun q : ℝ × ℝ => mS r ((q.1 : ℂ) + q.2 * Complex.I) := by
    funext q
    rw [← UT_eq h0 h1]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    rfl
  rw [h2]
  exact (mS_cont h0 h1).comp (by fun_prop)

theorem UT_far {r : ℝ} (h0 : 0 < r) (h1 : r < π) (x : Circ) {u : ℝ} (hu : r ≤ |u|) : UT r x u = UCirc x u := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h2 := UT_eq h0 h1 ⟨x, u⟩
  have h3 := UCirc_log ⟨x, u⟩
  rw [mS_far h0 h1 hu, ← h3] at h2
  exact h2

/-- The truncated kernel for φ(w) = sin(w/2) on the cylinder with its two ends: only log|z| is changed, where z is the
representative of w-w' with |Re z| ≤ π. -/
def kerCT (r : ℝ) (x : Circ) (u : ℝ) : Cyl → ℝ
  | .inl p => UT r (x - p.1) (u - p.2) - (|p.2| / 2 - Real.log 2)
  | .inr true => -u / 2
  | .inr false => u / 2

theorem kerCT_far {r : ℝ} (h0 : 0 < r) (h1 : r < π) (x : Circ) (u : ℝ) {c : Cyl} (h : ∀ p, c = .inl p → r ≤ |u - p.2|) :
    kerCT r x u c = kC0 (x, u) c := by
  have h2 : c ≠ .inl (x, u) := fun h3 => by
    have := h _ h3
    simp only [sub_self, abs_zero] at this
    linarith
  rw [← kerCyl_eq (q := (x, u)) h2]
  rcases c with p | b
  · change UT r _ _ - _ = UCirc _ _ - _
    rw [UT_far h0 h1 _ (h p rfl)]
  · cases b <;> rfl

theorem zinv_coe {ζ : ℂ} (h : ζ ≠ 0) : zinv (ζ : OnePoint ℂ) = .inl (((Complex.arg ζ : ℝ) : Circ), -Real.log ‖ζ‖) := by
  simp [zinv, h]

theorem coe_circ_cont : Continuous fun x : ℝ => (x : Circ) := AddCircle.continuous_mk' (2 * π)

theorem wcirc_cont : Continuous fun w : ℂ => ((w.re : Circ), w.im) :=
  (coe_circ_cont.comp Complex.continuous_re).prodMk Complex.continuous_im

theorem zC_circ_cont : Continuous fun w : ℂ => zC (w.re : Circ) w.im :=
  Continuous.comp (g := fun q : Circ × ℝ => zC q.1 q.2) (f := fun w : ℂ => ((w.re : Circ), w.im)) zC_cont wcirc_cont

theorem zinv_near_inf {r : ℝ} {w ζ : ℂ} (h4 : Real.exp (r - w.im) < ‖ζ‖) (p : Circ × ℝ)
    (hp : zinv (ζ : OnePoint ℂ) = .inl p) : r ≤ |w.im - p.2| := by
  have h5 : 0 < ‖ζ‖ := (Real.exp_pos _).trans h4
  have h6 : r - w.im < Real.log ‖ζ‖ := (Real.lt_log_iff_exp_lt h5).2 h4
  rw [zinv_coe (norm_pos_iff.1 h5)] at hp
  rw [← Sum.inl_injective hp]
  change r ≤ |w.im - -Real.log ‖ζ‖|
  exact (le_abs_self _).trans' (by linarith)

theorem zinv_near_zero {r : ℝ} {w ζ : ℂ} (hq : ‖ζ‖ < Real.exp (-r - w.im)) (p : Circ × ℝ)
    (hp : zinv (ζ : OnePoint ℂ) = .inl p) : r ≤ |w.im - p.2| := by
  by_cases h4 : ζ = 0
  · have h5 : zinv ((0:ℂ) : OnePoint ℂ) = .inr true := by simp [zinv]
    rw [h4, h5] at hp
    cases hp
  · rw [zinv_coe h4] at hp
    rw [← Sum.inl_injective hp]
    have h5 : Real.log ‖ζ‖ < -r - w.im := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h4)).2 hq
    change r ≤ |w.im - -Real.log ‖ζ‖|
    refine le_trans ?_ (neg_abs_le _ |> neg_le.1)
    linarith

/-- e^{iw}. -/
def zE (w : ℂ) : ℂ := zC (w.re : Circ) w.im

theorem zE_cont : Continuous zE := zC_circ_cont

/-- The kernel in the coordinate ζ on the sphere. -/
def kS (w : ℂ) (p : OnePoint ℂ) : ℝ := (p.elim 0 fun ζ => Real.log (‖zE w - ζ‖ / (1 + ‖ζ‖))) + w.im / 2 + tauS p

theorem kS_eq {w : ℂ} {p : OnePoint ℂ} (h : p ≠ (zE w : ℂ)) : kS w p = kC0 ((w.re : Circ), w.im) (zinv p) := by
  unfold kS kC0
  rw [zeta_zinv]
  congr 2
  induction p using OnePoint.rec with
  | infty => rfl
  | coe ζ =>
    have h7 : zE w - ζ ≠ 0 := fun h8 => h (by rw [sub_eq_zero.1 h8])
    have h8 : 0 < 1 + ‖ζ‖ := by positivity
    change Real.log (‖zE w - ζ‖ / (1 + ‖ζ‖)) = Real.log ‖(zE w - ζ) / 2‖ - Real.log ((1 + ‖ζ‖) / 2)
    rw [norm_div, Complex.norm_ofNat, Real.log_div (norm_ne_zero_iff.2 h7) two_ne_zero, Real.log_div h8.ne' two_ne_zero,
      Real.log_div (norm_ne_zero_iff.2 h7) h8.ne']
    ring

theorem kS_cont_inf (w₀ : ℂ) : ContinuousAt (fun q : ℂ × OnePoint ℂ => kS q.1 q.2) (w₀, OnePoint.infty) := by
  have h1 := elim_cont (m := fun w ζ => ‖zE w - ζ‖) (C := fun w => 1 + ‖zE w‖) (t₀ := w₀)
    (continuous_const.add zE_cont.norm).continuousAt fun w ζ => by
      have h4 := norm_sub_le (zE w) ζ
      have h5 : ‖ζ‖ - ‖zE w‖ ≤ ‖zE w - ζ‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      rw [abs_le]
      constructor <;> linarith [norm_nonneg (zE w)]
  have h2 : Continuous fun q : ℂ × OnePoint ℂ => q.1.im / 2 := by fun_prop
  have h3 : Continuous fun q : ℂ × OnePoint ℂ => tauS q.2 := tauS_cont.comp continuous_snd
  exact (h1.add h2.continuousAt).add h3.continuousAt

theorem kS_cont_zero (w₀ : ℂ) : ContinuousAt (fun q : ℂ × ℂ => kS q.1 (q.2 : OnePoint ℂ)) (w₀, 0) := by
  have c0 : Continuous fun q : ℂ × ℂ => zE q.1 - q.2 := (zE_cont.comp continuous_fst).sub continuous_snd
  have c1 : ContinuousAt (fun q : ℂ × ℂ => ‖zE q.1 - q.2‖ / (1 + ‖q.2‖)) (w₀, 0) :=
    (c0.norm.div (by fun_prop) fun q => by positivity).continuousAt
  have c2 : ContinuousAt (fun q : ℂ × ℂ => Real.log (‖zE q.1 - q.2‖ / (1 + ‖q.2‖))) (w₀, 0) := by
    refine c1.log ?_
    simp only [sub_zero, norm_zero, add_zero, div_one]
    exact norm_ne_zero_iff.2 (zC_ne _ _)
  have h2 : Continuous fun q : ℂ × ℂ => q.1.im / 2 := by fun_prop
  have h3 : Continuous fun q : ℂ × ℂ => tauS (q.2 : OnePoint ℂ) := tauS_cont.comp (OnePoint.continuous_coe.comp continuous_snd)
  exact (c2.add h2.continuousAt).add h3.continuousAt

theorem kerCT_cont_cyl {r : ℝ} (h0 : 0 < r) (h1 : r < π) (w₀ : ℂ) {ζ₀ : ℂ} (hζ : ζ₀ ≠ 0) :
    ContinuousAt (fun q : ℂ × ℂ => kerCT r (q.1.re : Circ) q.1.im (zinv (q.2 : OnePoint ℂ))) (w₀, ζ₀) := by
  have h2 : (fun q : ℂ × ℂ => UT r ((q.1.re : Circ) - ((Complex.arg q.2 : ℝ) : Circ)) (q.1.im - -Real.log ‖q.2‖) -
      (|(-Real.log ‖q.2‖)| / 2 - Real.log 2)) =ᶠ[𝓝 (w₀, ζ₀)]
        fun q => kerCT r (q.1.re : Circ) q.1.im (zinv (q.2 : OnePoint ℂ)) := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne hζ] with q hq
    rw [zinv_coe hq]
    rfl
  refine ContinuousAt.congr ?_ h2
  have c1 : ContinuousAt (fun q : ℂ × ℂ => ((Complex.arg q.2 : ℝ) : Circ)) (w₀, ζ₀) :=
    ContinuousAt.comp (f := Prod.snd) (x := (w₀, ζ₀)) (g := fun ζ : ℂ => ((Complex.arg ζ : ℝ) : Circ))
      (Complex.continuousAt_arg_coe_angle hζ) continuousAt_snd
  have c2 : ContinuousAt (fun q : ℂ × ℂ => -Real.log ‖q.2‖) (w₀, ζ₀) :=
    (((by fun_prop : Continuous fun q : ℂ × ℂ => ‖q.2‖).continuousAt).log (norm_ne_zero_iff.2 hζ)).neg
  have c3 : ContinuousAt (fun q : ℂ × ℂ => (q.1.re : Circ)) (w₀, ζ₀) :=
    (coe_circ_cont.comp (Complex.continuous_re.comp continuous_fst)).continuousAt
  have c4 : ContinuousAt (fun q : ℂ × ℂ => ((q.1.re : Circ) - ((Complex.arg q.2 : ℝ) : Circ), q.1.im - -Real.log ‖q.2‖))
      (w₀, ζ₀) := (c3.sub c1).prodMk ((by fun_prop : Continuous fun q : ℂ × ℂ => q.1.im).continuousAt.sub c2)
  exact (ContinuousAt.comp (g := fun q : Circ × ℝ => UT r q.1 q.2) (UT_cont h0 h1).continuousAt c4).sub
    ((c2.abs.div_const 2).sub continuousAt_const)

theorem kerCT_cont_inf {r : ℝ} (h0 : 0 < r) (h1 : r < π) (w₀ : ℂ) :
    ContinuousAt (fun q : ℂ × OnePoint ℂ => kerCT r (q.1.re : Circ) q.1.im (zinv q.2)) (w₀, OnePoint.infty) := by
  have h2 : ∀ᶠ q : ℂ × OnePoint ℂ in 𝓝 (w₀, OnePoint.infty), psi q.2 < (1 + Real.exp (r - q.1.im))⁻¹ := by
    have c1 : Continuous fun q : ℂ × OnePoint ℂ => psi q.2 := psi_cont.comp continuous_snd
    have c2 : Continuous fun q : ℂ × OnePoint ℂ => (1 + Real.exp (r - q.1.im))⁻¹ :=
      (by fun_prop : Continuous fun q : ℂ × OnePoint ℂ => 1 + Real.exp (r - q.1.im)).inv₀ fun q => by positivity
    refine c1.continuousAt.eventually_lt c2.continuousAt ?_
    change (0:ℝ) < _
    positivity
  refine (kS_cont_inf w₀).congr ?_
  filter_upwards [h2] with q hq
  obtain ⟨w, p⟩ := q
  induction p using OnePoint.rec with
  | infty =>
    change (0:ℝ) + w.im / 2 + 0 = w.im / 2
    ring
  | coe ζ =>
    have h4 : Real.exp (r - w.im) < ‖ζ‖ := by
      have h5 : (1 + ‖ζ‖)⁻¹ < (1 + Real.exp (r - w.im))⁻¹ := hq
      have := (inv_lt_inv₀ (by positivity) (by positivity)).1 h5
      linarith
    change kS w ζ = kerCT r (w.re : Circ) w.im (zinv ζ)
    rw [kerCT_far h0 h1 _ _ (zinv_near_inf h4)]
    refine kS_eq fun h => ?_
    rw [OnePoint.coe_injective h, zE, zC_norm] at h4
    linarith [Real.exp_lt_exp.1 h4]

theorem kerCT_cont_zero {r : ℝ} (h0 : 0 < r) (h1 : r < π) (w₀ : ℂ) :
    ContinuousAt (fun q : ℂ × ℂ => kerCT r (q.1.re : Circ) q.1.im (zinv (q.2 : OnePoint ℂ))) (w₀, 0) := by
  have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (w₀, (0:ℂ)), ‖q.2‖ < Real.exp (-r - q.1.im) := by
    have c1 : Continuous fun q : ℂ × ℂ => ‖q.2‖ := by fun_prop
    have c2 : Continuous fun q : ℂ × ℂ => Real.exp (-r - q.1.im) := by fun_prop
    refine c1.continuousAt.eventually_lt c2.continuousAt ?_
    change ‖(0:ℂ)‖ < _
    rw [norm_zero]; exact Real.exp_pos _
  refine (kS_cont_zero w₀).congr ?_
  filter_upwards [h2] with q hq
  obtain ⟨w, ζ⟩ := q
  change kS w ζ = kerCT r (w.re : Circ) w.im (zinv ζ)
  rw [kerCT_far h0 h1 _ _ (zinv_near_zero hq)]
  refine kS_eq fun h => ?_
  have h4 : ‖ζ‖ < Real.exp (-r - w.im) := hq
  rw [OnePoint.coe_injective h, zE, zC_norm] at h4
  linarith [Real.exp_lt_exp.1 h4]

/-- The truncated kernel is continuous in w and in the coordinate ζ = e^{iw'} on the sphere. -/
theorem kerCT_cont {r : ℝ} (h0 : 0 < r) (h1 : r < π) :
    Continuous fun q : ℂ × OnePoint ℂ => kerCT r (q.1.re : Circ) q.1.im (zinv q.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨w₀, p⟩ => ?_
  induction p using OnePoint.rec with
  | infty => exact kerCT_cont_inf h0 h1 w₀
  | coe ζ₀ =>
    refine cont_coe ?_
    by_cases hζ : ζ₀ = 0
    · subst hζ
      exact kerCT_cont_zero h0 h1 w₀
    · exact kerCT_cont_cyl h0 h1 w₀ hζ

/-- A point of the circle as the real part of a complex number with given imaginary part. -/
theorem ker_shift (w : ℂ) (x : ℝ) (v : ℝ) (f : Circ → ℝ → ℝ) :
    f ((w.re : Circ) - (x : Circ)) (w.im - v) = f ((w + -(⟨x, v⟩ : ℂ)).re : Circ) (w + -(⟨x, v⟩ : ℂ)).im := by
  rw [← AddCircle.coe_sub]
  simp [sub_eq_add_neg]

theorem im_log (w : ℂ) (σ : ℝ) : σ * w.im / 2 = Real.log ‖Complex.exp (-(σ * Complex.I * w / 2))‖ := by
  rw [Complex.norm_exp, Real.log_exp]
  have h : -(σ * Complex.I * w / 2) = ((σ / 2 * w.im : ℝ) : ℂ) + ((-(σ / 2 * w.re) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> ring
  rw [h]
  simp
  ring

/-- The mean of the kernel ∓Im w/2 of the ends. -/
theorem mean_im {r : ℝ} (h0 : 0 < r) (w : ℂ) (σ : ℝ) :
    CircleIntegrable (fun z : ℂ => σ * z.im / 2) w r ∧ circleAverage (fun z : ℂ => σ * z.im / 2) w r = σ * w.im / 2 := by
  have h1 : (fun z : ℂ => σ * z.im / 2) = fun z => Real.log ‖Complex.exp (-(σ * Complex.I * z / 2))‖ := funext fun z => im_log z σ
  have h2 : ∀ s : Set ℂ, AnalyticOnNhd ℂ (fun z => Complex.exp (-(σ * Complex.I * z / 2))) s := fun s z _ =>
    (by fun_prop : Differentiable ℂ fun z => Complex.exp (-(σ * Complex.I * z / 2))).analyticAt z
  refine ⟨by rw [h1]; exact log_circ_int h0 (h2 _), ?_⟩
  rw [h1, AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (h2 _) fun _ _ => Complex.exp_ne_zero _, im_log w σ]

/-- **The kernel for φ(w) = sin(w/2)** on the cylinder with its two ends and its truncation at the radii r < π. -/
theorem logKer_circ : LogKer zeta (fun w c => kerCyl (w.re : Circ) w.im c) (fun r w c => kerCT r (w.re : Circ) w.im c)
    (fun r w p => kerCT r (w.re : Circ) w.im (zinv p)) π where
  mzeta := zeta_meas
  pos := Real.pi_pos
  meas := by
    have h1 : Measurable fun q : ℂ × Cyl => (((q.1.re : Circ), q.1.im), q.2) :=
      (wcirc_cont.measurable.comp measurable_fst).prodMk measurable_snd
    exact kerCyl_meas.comp h1
  bdd := fun R => by
    refine ⟨|R| / 2 + Real.log 2, fun w hw c => ?_⟩
    have hR : |w.im| ≤ |R| := (Complex.abs_im_le_norm w).trans (hw.trans (le_abs_self R))
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rcases c with p | b
    · have h1 := UCirc_le ((w.re : Circ) - p.1) (w.im - p.2)
      have h3 := abs_sub w.im p.2
      change UCirc _ _ - (|p.2| / 2 - Real.log 2) ≤ _
      linarith
    · have h4 := abs_le.1 hR
      cases b
      · change w.im / 2 ≤ _; linarith
      · change -w.im / 2 ≤ _; linarith
  int := fun r h0 _ w c => by
    rcases c with ⟨x, v⟩ | b
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      have h1 : (fun z : ℂ => kerCyl (z.re : Circ) z.im (.inl ((x : Circ), v))) =
          fun z => Real.log ‖Complex.sin ((z + -(⟨x, v⟩ : ℂ)) / 2)‖ - (|v| / 2 - Real.log 2) := funext fun z => by
        rw [← UCirc_log, ← ker_shift z x v UCirc]; rfl
      change CircleIntegrable (fun z : ℂ => kerCyl (z.re : Circ) z.im (.inl ((x : Circ), v))) w r
      rw [h1]
      refine (log_circ_int (f := fun z => Complex.sin ((z + -(⟨x, v⟩ : ℂ)) / 2)) h0 fun z _ => ?_).fun_sub
        (circleIntegrable_const _ w r)
      exact (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.sin ((z + -(⟨x, v⟩ : ℂ)) / 2)).analyticAt z
    · cases b
      · have := (mean_im h0 w 1).1
        simp only [one_mul] at this; exact this
      · have := (mean_im h0 w (-1)).1
        simp only [neg_mul, one_mul] at this; exact this
  mean := fun r h0 hr w c => by
    rcases c with ⟨x, v⟩ | b
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      have h1 : (fun z : ℂ => kerCyl (z.re : Circ) z.im (.inl ((x : Circ), v))) =
          fun z => Real.log ‖Complex.sin ((z + -(⟨x, v⟩ : ℂ)) / 2)‖ - (|v| / 2 - Real.log 2) := funext fun z => by
        rw [← UCirc_log, ← ker_shift z x v UCirc]; rfl
      change circleAverage (fun z : ℂ => kerCyl (z.re : Circ) z.im (.inl ((x : Circ), v))) w r =
        UT r ((w.re : Circ) - (x : Circ)) (w.im - v) - (|v| / 2 - Real.log 2)
      rw [h1, circleAverage_fun_sub (log_circ_int (f := fun z => Complex.sin ((z + -(⟨x, v⟩ : ℂ)) / 2)) h0 fun z _ =>
        (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.sin ((z + -(⟨x, v⟩ : ℂ)) / 2)).analyticAt z)
          (circleIntegrable_const _ w r), circleAverage_const, mean_shift (fun z => Real.log ‖Complex.sin (z / 2)‖),
        ker_shift w x v (UT r), UT_eq h0 hr]
      rfl
    · cases b
      · have := (mean_im h0 w 1).2
        simp only [one_mul] at this; exact this
      · have := (mean_im h0 w (-1)).2
        simp only [neg_mul, one_mul] at this; exact this
  onSphere := fun r w c => by rw [zinv_zeta]
  cont := fun r h0 hr => kerCT_cont h0 hr
  lip := fun r r' h0 h hr w c => by
    rcases c with ⟨x, v⟩ | b
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      have h1 := mS_lip h0 h hr (w + -(⟨x, v⟩ : ℂ))
      rw [← UT_eq h0 (h.trans_lt hr), ← UT_eq (h0.trans_le h) hr, ← ker_shift w x v (UT r), ← ker_shift w x v (UT r')] at h1
      change UT r' ((w.re : Circ) - (x : Circ)) (w.im - v) - (|v| / 2 - Real.log 2) ≤
        UT r ((w.re : Circ) - (x : Circ)) (w.im - v) - (|v| / 2 - Real.log 2) ∧
        UT r ((w.re : Circ) - (x : Circ)) (w.im - v) - (|v| / 2 - Real.log 2) ≤
        UT r' ((w.re : Circ) - (x : Circ)) (w.im - v) - (|v| / 2 - Real.log 2) + Real.log (r / r')
      constructor <;> linarith [h1.1, h1.2]
    · have h2 : 0 ≤ Real.log (r / r') := Real.log_nonneg ((one_le_div h0).2 h)
      cases b <;> exact ⟨le_rfl, le_add_of_nonneg_right h2⟩

/-! ### φ(w) = sinh(w/2) -/

theorem swap_norm (z : ℂ) : ‖swap z‖ = ‖z‖ := by
  have := swap_dist z 0
  rwa [dist_eq_norm, dist_eq_norm, show swap 0 = 0 from rfl, sub_zero, sub_zero] at this

theorem circ_int_swap {f : ℂ → ℝ} {w : ℂ} {r : ℝ} (h : CircleIntegrable f (swap w) r) :
    CircleIntegrable (fun z => f (swap z)) w r := by
  have hper : Function.Periodic (fun θ => f (circleMap (swap w) r θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap (swap w) r θ]
  have h1 := (hper.intervalIntegrable₀ Real.two_pi_pos.ne' h (π / 2 - 0) (π / 2 - 2 * π)).comp_sub_left (π / 2)
  unfold CircleIntegrable
  simp only [swap_circle]
  simpa using h1

/-- The kernels are compatible with the reflection x + iy ↦ y + ix. -/
theorem LogKer.reflect {Y : Type*} [MeasurableSpace Y] {ζ : Y → OnePoint ℂ} {k : ℂ → Y → ℝ} {kT : ℝ → ℂ → Y → ℝ}
    {FT : ℝ → ℂ → OnePoint ℂ → ℝ} {r₁ : ℝ} (hk : LogKer ζ k kT FT r₁) :
    LogKer ζ (fun w y => k (swap w) y) (fun r w y => kT r (swap w) y) (fun r w p => FT r (swap w) p) r₁ where
  mzeta := hk.mzeta
  pos := hk.pos
  meas := hk.meas.comp ((swap_cont.measurable.comp measurable_fst).prodMk measurable_snd)
  bdd := fun R => by
    obtain ⟨B, hB⟩ := hk.bdd R
    exact ⟨B, fun w hw y => hB _ (by rwa [swap_norm]) y⟩
  int := fun r h0 h1 w y => circ_int_swap (hk.int r h0 h1 (swap w) y)
  mean := fun r h0 h1 w y => (mean_swap (fun z => k z y) w r).trans (hk.mean r h0 h1 (swap w) y)
  onSphere := fun r w y => hk.onSphere r (swap w) y
  cont := fun r h0 h1 => (hk.cont r h0 h1).comp ((swap_cont.comp continuous_fst).prodMk continuous_snd)
  lip := fun r r' h0 h h1 w y => hk.lip r r' h0 h h1 (swap w) y

/-- **The kernel for φ(w) = sinh(w/2)** on the cylinder with its two ends, in the coordinates (Im, Re), and its truncation. -/
theorem logKer_plane : LogKer zeta (fun w c => kerCyl (w.im : Circ) w.re c) (fun r w c => kerCT r (w.im : Circ) w.re c)
    (fun r w p => kerCT r (w.im : Circ) w.re (zinv p)) π := logKer_circ.reflect

#print axioms logKer_line
#print axioms logKer_circ
#print axioms logKer_plane

end XXZ.AnnalsGibbs.TBA.Trunc
end
