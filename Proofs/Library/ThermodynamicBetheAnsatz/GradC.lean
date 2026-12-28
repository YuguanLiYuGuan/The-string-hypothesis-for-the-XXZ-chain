import AnnalsGibbs.ClaudeTBAGradW
import AnnalsGibbs.ClaudeTBAPotC
import AnnalsGibbs.ClaudeTBAPlC
import AnnalsGibbs.ClaudeTBALineD

/-!
(5.2) of 09_segments.tex in W^{1,p}_loc for Δ > 1.  In the coordinate ζ = e^{iw} the kernel 𝓛 and its gradient on the cylinder are
the kernels of the plane up to bounded factors and bounded summands, and an integral over |Im w| ≤ R is bounded by an integral
over a square in the plane by polar coordinates.  So the approximation in L^p on the plane gives the one on the cylinder.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad
open Axis

/-- The derivative sinh v/(2(cosh v - cos θ)) of log|sin((θ+iv)/2)| in v. -/
def kH (θ : Circ) (v : ℝ) : ℝ := Real.sinh v / (2 * (Real.cosh v - (AddCircle.toCircle θ : ℂ).re))

theorem kH_coe (θ v : ℝ) : kH (θ : Circ) v = Real.sinh v / (2 * (Real.cosh v - Real.cos θ)) := by
  unfold kH
  rw [Ang.toCircle_coe, Complex.exp_ofReal_mul_I_re]

/-- The derivative of the kernel 𝓛(θ+iv, ·) in θ; it is zero at the two ends. -/
def dC₁ (θ : Circ) (v : ℝ) : Cyl → ℝ
  | .inl p => Ang.kV (θ - p.1) (v - p.2)
  | .inr _ => 0

/-- The derivative of the kernel 𝓛(θ+iv, ·) in v; it is ∓1/2 at the two ends. -/
def dC₂ (θ : Circ) (v : ℝ) : Cyl → ℝ
  | .inl p => kH (θ - p.1) (v - p.2)
  | .inr true => -1 / 2
  | .inr false => 1 / 2

/-- The θ-component of the gradient of the potential on the cylinder. -/
def gC₁ (μ : Measure Cyl) (θ : Circ) (v : ℝ) : ℝ := ∫ c, dC₁ θ v c ∂μ

/-- The v-component of the gradient of the potential on the cylinder. -/
def gC₂ (μ : Measure Cyl) (θ : Circ) (v : ℝ) : ℝ := ∫ c, dC₂ θ v c ∂μ

namespace Grad

/-! ### From the plane to the cylinder and from the cylinder to its cover -/

/-- One radius: the substitution r = e^{-v}. -/
theorem exp_line (G : ℝ → ℝ≥0∞) (R : ℝ) : ∫⁻ v in Icc (-R) R, G (Real.exp (-v)) ≤
    ENNReal.ofReal (Real.exp (2 * R)) * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * (Iic (Real.exp R)).indicator G r := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hd : ∀ v ∈ Icc (-R) R, HasDerivWithinAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-v)) (Icc (-R) R) v := fun v _ => by
    have h1 := ((hasDerivAt_neg v).exp).hasDerivWithinAt (s := Icc (-R) R)
    simpa using h1
  have hi : InjOn (fun v : ℝ => Real.exp (-v)) (Icc (-R) R) := fun a _ b _ h => neg_injective (Real.exp_injective h)
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hd hi
    fun r => ENNReal.ofReal (Real.exp (2 * R)) * (ENNReal.ofReal r * (Iic (Real.exp R)).indicator G r)
  calc ∫⁻ v in Icc (-R) R, G (Real.exp (-v))
      ≤ ∫⁻ v in Icc (-R) R, ENNReal.ofReal |-Real.exp (-v)| * (ENNReal.ofReal (Real.exp (2 * R)) *
          (ENNReal.ofReal (Real.exp (-v)) * (Iic (Real.exp R)).indicator G (Real.exp (-v)))) := by
        refine setLIntegral_mono' measurableSet_Icc fun v hv => ?_
        rw [indicator_of_mem (show Real.exp (-v) ∈ Iic (Real.exp R) from Real.exp_le_exp.2 (by linarith [hv.1])), abs_neg,
          abs_of_pos (Real.exp_pos _), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
        refine le_mul_of_one_le_left zero_le ?_
        rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
        linarith [hv.2]
    _ = _ := h1.symm
    _ ≤ _ := by
        refine lintegral_mono_set ?_
        rintro _ ⟨v, -, rfl⟩
        exact Real.exp_pos _

/-- An integral over |v| ≤ R on the cylinder in the coordinate ζ = e^{iw} is bounded by an integral over a square. -/
theorem zC_box {F : ℂ → ℝ≥0∞} (hF : Measurable F) (R : ℝ) :
    ∫⁻ q, F (zC q.1 q.2) ∂(boxC R) ≤ ENNReal.ofReal (Real.exp (2 * R)) * ∫⁻ q, F (wL q) ∂(box (Real.exp R)) := by
  have hm : Measurable fun q : Circ × ℝ => F (zC q.1 q.2) := hF.comp zC_cont.measurable
  set K : Set (ℝ × ℝ) := Icc (-Real.exp R) (Real.exp R) ×ˢ Icc (-Real.exp R) (Real.exp R) with hK
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  set f : ℝ × ℝ → ℝ≥0∞ := K.indicator fun q => F (wL q) with hf
  have hfm : Measurable f := (hF.comp wL_meas).indicator hKm
  have hpm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hfm.comp (by fun_prop))
  have h1 : ∀ θ : ℝ, ∫⁻ v in Icc (-R) R, F (zC (θ : Circ) v) ≤ ENNReal.ofReal (Real.exp (2 * R)) *
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * f (r * Real.cos θ, r * Real.sin θ) := by
    intro θ
    have h2 := exp_line (fun r => F (wL (r * Real.cos θ, r * Real.sin θ))) R
    have h3 : ∀ v, F (zC (θ : Circ) v) = F (wL (Real.exp (-v) * Real.cos θ, Real.exp (-v) * Real.sin θ)) := fun v => by
      rw [zC_coe]; rfl
    simp only [h3]
    refine h2.trans (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun r hr => mul_le_mul' le_rfl ?_))
    by_cases h : r ∈ Iic (Real.exp R)
    · have hr0 : 0 < r := hr
      have a1 : |r * Real.cos θ| ≤ Real.exp R := by
        rw [abs_mul, abs_of_pos hr0]
        exact (mul_le_of_le_one_right hr0.le (Real.abs_cos_le_one θ)).trans h
      have a2 : |r * Real.sin θ| ≤ Real.exp R := by
        rw [abs_mul, abs_of_pos hr0]
        exact (mul_le_of_le_one_right hr0.le (Real.abs_sin_le_one θ)).trans h
      rw [indicator_of_mem h, hf, indicator_of_mem (show (r * Real.cos θ, r * Real.sin θ) ∈ K from ⟨abs_le.1 a1, abs_le.1 a2⟩)]
    · rw [indicator_of_notMem h]; exact zero_le
  have h4 : ∫⁻ θ in Ioc (-π) (-π + 2 * π), ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * f (r * Real.cos θ, r * Real.sin θ) =
      ∫⁻ q, F (wL q) ∂(box (Real.exp R)) := by
    rw [show -π + 2 * π = π by ring, setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := -π) (b := π)).symm, box_eq,
      ← lintegral_indicator hKm, ← lintegral_comp_polarCoord_symm]
    change _ = ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * f (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm' _ hpm]
  unfold boxC
  rw [lintegral_prod _ hm.aemeasurable,
    ← AddCircle.lintegral_preimage (2 * π) (-π) fun θ : Circ => ∫⁻ v in Icc (-R) R, F (zC θ v)]
  refine (lintegral_mono fun θ => h1 θ).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h4]

/-- An integral over n periods. -/
theorem cover_line (G : Circ → ℝ≥0∞) (a : ℝ) (n : ℕ) : ∫⁻ x in Ioc a (a + n * (2 * π)), G (x : Circ) = n * ∫⁻ y, G y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 ≤ (n:ℝ) * (2 * π) := by positivity
    have h1 : Ioc a (a + ((n + 1 : ℕ) : ℝ) * (2 * π)) =
        Ioc a (a + n * (2 * π)) ∪ Ioc (a + n * (2 * π)) (a + n * (2 * π) + 2 * π) := by
      rw [Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith [Real.pi_pos])]
      congr 1; push_cast; ring
    have h2 : Disjoint (Ioc a (a + n * (2 * π))) (Ioc (a + n * (2 * π)) (a + n * (2 * π) + 2 * π)) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    rw [h1, lintegral_union measurableSet_Ioc h2, ih, AddCircle.lintegral_preimage (2 * π) (a + n * (2 * π)) G]
    push_cast; ring

/-- An integral over a square in the covering plane is bounded by an integral over the cylinder. -/
theorem cover_box (R : ℝ) : ∃ N : ℕ, ∀ F : Circ × ℝ → ℝ≥0∞, Measurable F →
    ∫⁻ q, F ((q.1 : Circ), q.2) ∂(box R) ≤ N * ∫⁻ q, F q ∂(boxC R) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * R + 1) / (2 * π))
  rw [div_le_iff₀ Real.two_pi_pos] at hN
  refine ⟨N, fun F hF => ?_⟩
  have hc : Measurable fun q : ℝ × ℝ => ((q.1 : Circ), q.2) :=
    ((AddCircle.continuous_mk' (2 * π)).measurable.comp measurable_fst).prodMk measurable_snd
  have hFc : Measurable fun q : ℝ × ℝ => F ((q.1 : Circ), q.2) := hF.comp hc
  unfold box boxC
  rw [lintegral_prod_symm' _ hFc, lintegral_prod_symm' _ hF, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
  refine lintegral_mono fun v => ?_
  rw [← cover_line (fun θ => F (θ, v)) (-R - 1) N]
  refine lintegral_mono_set fun x hx => ⟨?_, ?_⟩
  · linarith [hx.1]
  · linarith [hx.2]

/-- Bounds uniform in the source pass from the cylinder to its cover. -/
theorem Unif.cover {k : Circ × ℝ → Cyl → ℝ} (h : Unif boxC k) : Unif box fun q : ℝ × ℝ => k ((q.1 : Circ), q.2) := by
  have hc : Measurable fun q : ℝ × ℝ => ((q.1 : Circ), q.2) :=
    ((AddCircle.continuous_mk' (2 * π)).measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨h.meas.comp ((hc.comp measurable_fst).prodMk measurable_snd), fun p hp hp2 R => ?_⟩
  obtain ⟨M, hM, hM'⟩ := h.unif p hp hp2 R
  obtain ⟨N, hN⟩ := cover_box R
  refine ⟨N * M, ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hM, fun y => ?_⟩
  exact (hN _ (meas_pow (h.meas.comp measurable_prodMk_right))).trans (mul_le_mul' le_rfl (hM' y))

/-! ### The gradient in the coordinate ζ = e^{iw} -/

/-- Im(e^{-iθ}z) and Re(e^{-iθ}z). -/
def eV (θ : Circ) (z : ℂ) : ℝ := (starRingEnd ℂ (AddCircle.toCircle θ : ℂ) * z).im
def eH (θ : Circ) (z : ℂ) : ℝ := (starRingEnd ℂ (AddCircle.toCircle θ : ℂ) * z).re

theorem conj_mul_norm (θ : Circ) (z : ℂ) : ‖starRingEnd ℂ (AddCircle.toCircle θ : ℂ) * z‖ = ‖z‖ := by
  rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul]

theorem eV_le (θ : Circ) (z : ℂ) : |eV θ z| ≤ ‖z‖ := (Complex.abs_im_le_norm _).trans_eq (conj_mul_norm θ z)
theorem eH_le (θ : Circ) (z : ℂ) : |eH θ z| ≤ ‖z‖ := (Complex.abs_re_le_norm _).trans_eq (conj_mul_norm θ z)

theorem conj_mul_cont : Continuous fun s : Circ × ℂ => starRingEnd ℂ (AddCircle.toCircle s.1 : ℂ) * s.2 := by
  have h1 : Continuous fun s : Circ × ℂ => (AddCircle.toCircle s.1 : ℂ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)
  exact (Complex.continuous_conj.comp h1).mul continuous_snd

theorem eV_cont : Continuous fun s : Circ × ℂ => eV s.1 s.2 := Complex.continuous_im.comp conj_mul_cont
theorem eH_cont : Continuous fun s : Circ × ℂ => eH s.1 s.2 := Complex.continuous_re.comp conj_mul_cont

/-- The gradient kernels in the coordinate ζ, and their regularization. -/
def ks (ℓ : Circ → ℂ → ℝ) (q : Circ × ℝ) (c : Cyl) : ℝ := Real.exp (-q.2) * dK (ℓ q.1) (zC q.1 q.2) (zeta c)
def ksr (ℓ : Circ → ℂ → ℝ) (n : ℕ) (q : Circ × ℝ) (c : Cyl) : ℝ :=
  Real.exp (-q.2) * dKr (ℓ q.1) (eps n) (zC q.1 q.2) (zeta c)

theorem ks_eV_inl (a b v w : ℝ) : ks eV ((a : Circ), v) (.inl ((b : Circ), w)) =
    Real.sin (a - b) / (2 * (Real.cosh (v - w) - Real.cos (a - b))) := by
  change Real.exp (-v) * (eV (a : Circ) (zC (a : Circ) v - zC (b : Circ) w) / ‖zC (a : Circ) v - zC (b : Circ) w‖ ^ 2) = _
  have e3 : Real.exp (-v - w) = Real.exp (-v) * Real.exp (-w) := by rw [← Real.exp_add]; congr 1
  have h1 : eV (a : Circ) (zC (a : Circ) v - zC (b : Circ) w) = Real.exp (-w) * Real.sin (a - b) := by
    unfold eV
    rw [zC_coe, zC_coe, Ang.toCircle_coe, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_sub]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [h1, zC_dist, e3]
  have h2 := Real.exp_pos (-v)
  have h3 := Real.exp_pos (-w)
  rw [show 2 * (Real.exp (-v) * Real.exp (-w)) * (Real.cosh (v - w) - Real.cos (a - b)) =
    (Real.exp (-v) * Real.exp (-w)) * (2 * (Real.cosh (v - w) - Real.cos (a - b))) by ring, ← mul_div_assoc, ← mul_assoc,
    mul_div_mul_left _ _ (by positivity)]

theorem ks_eH_inl {a b v w : ℝ} (h : 0 < Real.cosh (v - w) - Real.cos (a - b)) :
    1 / 2 - ks eH ((a : Circ), v) (.inl ((b : Circ), w)) = Real.sinh (v - w) / (2 * (Real.cosh (v - w) - Real.cos (a - b))) := by
  change 1 / 2 - Real.exp (-v) * (eH (a : Circ) (zC (a : Circ) v - zC (b : Circ) w) /
    ‖zC (a : Circ) v - zC (b : Circ) w‖ ^ 2) = _
  have e3 : Real.exp (-v - w) = Real.exp (-v) * Real.exp (-w) := by rw [← Real.exp_add]; congr 1
  have h1 : eH (a : Circ) (zC (a : Circ) v - zC (b : Circ) w) = Real.exp (-v) - Real.exp (-w) * Real.cos (a - b) := by
    unfold eH
    rw [zC_coe, zC_coe, Ang.toCircle_coe, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    linear_combination Real.exp (-v) * Real.sin_sq_add_cos_sq a
  rw [h1, zC_dist, e3]
  have h2 := Real.exp_pos (-v)
  have h3 := Real.exp_pos (-w)
  have h4 : Real.exp (-v) = Real.exp (-w) * Real.exp (-(v - w)) := by rw [← Real.exp_add]; congr 1; ring
  have h5 : Real.exp (-v) * ((Real.exp (-v) - Real.exp (-w) * Real.cos (a - b)) /
      (2 * (Real.exp (-v) * Real.exp (-w)) * (Real.cosh (v - w) - Real.cos (a - b)))) =
      (Real.exp (-(v - w)) - Real.cos (a - b)) / (2 * (Real.cosh (v - w) - Real.cos (a - b))) := by
    rw [show Real.exp (-v) - Real.exp (-w) * Real.cos (a - b) = Real.exp (-w) * (Real.exp (-(v - w)) - Real.cos (a - b)) by
      rw [mul_sub, ← h4]]
    field_simp
  rw [h5, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

theorem conj_self (θ : Circ) (v : ℝ) : starRingEnd ℂ (AddCircle.toCircle θ : ℂ) * (zC θ v - 0) = (Real.exp (-v) : ℂ) := by
  have h1 : starRingEnd ℂ (AddCircle.toCircle θ : ℂ) * (AddCircle.toCircle θ : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  unfold zC
  rw [sub_zero]
  linear_combination (Real.exp (-v) : ℂ) * h1

/-- ∂_θ 𝓛 in the coordinate ζ. -/
theorem dC₁_eq (q : Circ × ℝ) (c : Cyl) : dC₁ q.1 q.2 c = ks eV q c := by
  obtain ⟨x, v⟩ := q
  rcases c with ⟨x', w⟩ | b
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x'
    change Ang.kV ((a - b : ℝ) : Circ) (v - w) = ks eV ((a : Circ), v) (.inl ((b : Circ), w))
    rw [ks_eV_inl, Ang.kV_coe]
  · cases b with
    | true =>
      change 0 = Real.exp (-v) * ((starRingEnd ℂ (AddCircle.toCircle x : ℂ) * (zC x v - 0)).im / ‖zC x v - 0‖ ^ 2)
      rw [conj_self, Complex.ofReal_im, zero_div, mul_zero]
    | false => change 0 = Real.exp (-v) * 0; rw [mul_zero]

/-- ∂_v 𝓛 in the coordinate ζ, away from the source. -/
theorem dC₂_eq {q : Circ × ℝ} {c : Cyl} (h : c ≠ .inl q) : dC₂ q.1 q.2 c = 1 / 2 - ks eH q c := by
  obtain ⟨x, v⟩ := q
  rcases c with ⟨x', w⟩ | b
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x'
    change kH ((a - b : ℝ) : Circ) (v - w) = 1 / 2 - ks eH ((a : Circ), v) (.inl ((b : Circ), w))
    rw [ks_eH_inl (cosh_sub_cos_pos fun h' => h (by rw [h'.1, h'.2])), kH_coe]
  · cases b with
    | true =>
      change -1 / 2 = 1 / 2 - Real.exp (-v) * ((starRingEnd ℂ (AddCircle.toCircle x : ℂ) * (zC x v - 0)).re / ‖zC x v - 0‖ ^ 2)
      rw [conj_self, Complex.ofReal_re, sub_zero, zC_norm]
      have := Real.exp_pos (-v)
      field_simp
      norm_num
    | false => change 1 / 2 = 1 / 2 - Real.exp (-v) * 0; rw [mul_zero, sub_zero]

/-! ### The source does not matter almost everywhere -/

theorem ne_src (c : Cyl) (R : ℝ) : ∀ᵐ q ∂(boxC R), c ≠ .inl q := by
  rcases c with p | b
  · have h3 := (measurePreserving_sub_right volume p.1).quasiMeasurePreserving.ae Raw.ae_norm_pos
    have h5 : ∀ᵐ q ∂(boxC R), 0 < ‖q.1 - p.1‖ := Measure.quasiMeasurePreserving_fst.ae h3
    filter_upwards [h5] with q hq h
    rw [Sum.inl_injective h, sub_self, norm_zero] at hq
    exact lt_irrefl _ hq
  · exact ae_of_all _ fun q h => by cases h

theorem ne_src_meas : MeasurableSet {s : (Circ × ℝ) × Cyl | s.2 ≠ .inl s.1} := by
  let g : Cyl → (Circ × ℝ) × Bool := Sum.elim (fun p => (p, true)) (fun _ => (0, false))
  have hg : Measurable g := measurable_fun_sum (measurable_id.prodMk measurable_const) measurable_const
  have h1 : MeasurableSet {s : (Circ × ℝ) × Cyl | g s.2 = (s.1, true)} :=
    measurableSet_eq_fun (hg.comp measurable_snd) (measurable_fst.prodMk measurable_const)
  convert h1.compl using 1
  ext ⟨q, c⟩
  rcases c with p | b
  · simp [g, Sum.inl_injective.eq_iff]
  · simp [g]

theorem ne_src_ae (μ : Measure Cyl) [IsFiniteMeasure μ] (R : ℝ) : ∀ᵐ q ∂(boxC R), ∀ᵐ c ∂μ, c ≠ .inl q :=
  (Measure.ae_ae_comm ne_src_meas).2 (ae_of_all _ fun c => ne_src c R)

/-! ### Measurability -/

theorem exp_meas : Measurable fun s : (Circ × ℝ) × Cyl => Real.exp (-s.1.2) :=
  Real.measurable_exp.comp (measurable_snd.comp measurable_fst).neg

theorem off_axes (w' : ℂ) (R : ℝ) : ∀ᵐ q ∂(boxC R), (zC q.1 q.2 - w').re ≠ 0 ∧ (zC q.1 q.2 - w').im ≠ 0 := by
  set S : Set ℂ := {w | (w - w').re = 0 ∨ (w - w').im = 0} with hS
  have hSm : MeasurableSet S := by
    have h1 : Continuous fun w : ℂ => (w - w').re := by fun_prop
    have h2 : Continuous fun w : ℂ => (w - w').im := by fun_prop
    exact ((isClosed_eq h1 continuous_const).measurableSet).union (isClosed_eq h2 continuous_const).measurableSet
  have hF : Measurable (S.indicator fun _ : ℂ => (1 : ℝ≥0∞)) := measurable_const.indicator hSm
  have h0 : ∫⁻ q, S.indicator (fun _ : ℂ => (1 : ℝ≥0∞)) (zC q.1 q.2) ∂(boxC R) = 0 := by
    refine le_antisymm ((zC_box hF R).trans ?_) zero_le
    have h1 : ∫⁻ q, S.indicator (fun _ : ℂ => (1 : ℝ≥0∞)) (wL q) ∂(box (Real.exp R)) = 0 := by
      have h5 : Measurable fun q : ℝ × ℝ => S.indicator (fun _ : ℂ => (1 : ℝ≥0∞)) (wL q) := hF.comp wL_meas
      rw [lintegral_eq_zero_iff h5]
      filter_upwards [box_off (Real.exp R) w'.re w'.im] with q hq
      refine indicator_of_notMem (fun h => ?_) _
      rcases h with h | h
      · rw [Complex.sub_re, wL_re] at h; exact hq.1 (sub_eq_zero.1 h)
      · rw [Complex.sub_im] at h; simp only [wL] at h; exact hq.2 (sub_eq_zero.1 (by simpa using h))
    rw [h1, mul_zero]
  have h2 : Measurable fun q : Circ × ℝ => S.indicator (fun _ : ℂ => (1 : ℝ≥0∞)) (zC q.1 q.2) := hF.comp zC_cont.measurable
  rw [lintegral_eq_zero_iff h2] at h0
  filter_upwards [h0] with q hq
  by_contra h
  have h3 : zC q.1 q.2 ∈ S := by
    by_contra h4
    exact h ⟨fun h5 => h4 (Or.inl h5), fun h5 => h4 (Or.inr h5)⟩
  rw [indicator_of_mem h3] at hq
  exact one_ne_zero hq

section Ell
variable {ℓ : Circ → ℂ → ℝ} (hc : Continuous fun s : Circ × ℂ => ℓ s.1 s.2) (hb : ∀ θ z, |ℓ θ z| ≤ ‖z‖)
include hc

theorem ell_meas : Measurable fun s : (Circ × ℝ) × ℂ => ℓ s.1.1 (zC s.1.1 s.1.2 - s.2) := by
  have h1 : Continuous fun s : (Circ × ℝ) × ℂ => (s.1.1, zC s.1.1 s.1.2 - s.2) :=
    (continuous_fst.comp continuous_fst).prodMk ((zC_cont.comp continuous_fst).sub continuous_snd)
  exact (hc.comp h1).measurable

theorem ks_meas : Measurable fun s : (Circ × ℝ) × Cyl => ks ℓ s.1 s.2 := by
  have h1 : Measurable fun s : (Circ × ℝ) × ℂ => ℓ s.1.1 (zC s.1.1 s.1.2 - s.2) / ‖zC s.1.1 s.1.2 - s.2‖ ^ 2 :=
    (ell_meas hc).div ((((zC_cont.comp continuous_fst).sub continuous_snd).norm).pow 2).measurable
  have h2 := meas_elim₀ (f := fun (q : Circ × ℝ) (w : ℂ) => ℓ q.1 (zC q.1 q.2 - w) / ‖zC q.1 q.2 - w‖ ^ 2) h1
  exact exp_meas.mul (h2.comp (measurable_fst.prodMk (zeta_meas.comp measurable_snd)))

theorem ksr_meas (n : ℕ) : Measurable fun s : (Circ × ℝ) × Cyl => ksr ℓ n s.1 s.2 := by
  have h1 : Measurable fun s : (Circ × ℝ) × ℂ => ℓ s.1.1 (zC s.1.1 s.1.2 - s.2) / (‖zC s.1.1 s.1.2 - s.2‖ ^ 2 + eps n ^ 2) :=
    (ell_meas hc).div (((((zC_cont.comp continuous_fst).sub continuous_snd).norm).pow 2).add continuous_const).measurable
  have h2 := meas_elim₀ (f := fun (q : Circ × ℝ) (w : ℂ) => ℓ q.1 (zC q.1 q.2 - w) / (‖zC q.1 q.2 - w‖ ^ 2 + eps n ^ 2)) h1
  exact exp_meas.mul (h2.comp (measurable_fst.prodMk (zeta_meas.comp measurable_snd)))

/-! ### The approximation in L^p -/

include hb

/-- The gradient kernel on the cylinder is approximated by bounded kernels in L^p on |v| ≤ R, 1 ≤ p < 2. -/
theorem ks_appr {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) (R : ℝ) :
    Appr (boxC R) p (ks ℓ) (ksr ℓ) (fun n => Real.exp R * (1 / (2 * eps n)))
      (fun n => ENNReal.ofReal (Real.exp R ^ p * eps n ^ (1 - p/2)) * (ENNReal.ofReal (Real.exp (2 * R)) *
        ((Jb (1/2 + p/4) + ENNReal.ofReal (2 * Real.exp R)) * (Jb (1/2 + p/4) + ENNReal.ofReal (2 * Real.exp R))))) where
  meas := ks_meas hc
  measr := ksr_meas hc
  bdd n := by
    filter_upwards [boxC_mem R] with q hq c
    unfold ksr
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hq.1])) (dKr_bound (hb q.1) (eps_pos n) _ _) (abs_nonneg _)
      (Real.exp_pos _).le
  err n c := by
    have key : ∀ y : OnePoint ℂ, ∫⁻ q : Circ × ℝ, ENNReal.ofReal |Real.exp (-q.2) * dK (ℓ q.1) (zC q.1 q.2) y -
        Real.exp (-q.2) * dKr (ℓ q.1) (eps n) (zC q.1 q.2) y| ^ p ∂(boxC R) ≤
        ENNReal.ofReal (Real.exp R ^ p * eps n ^ (1 - p/2)) * (ENNReal.ofReal (Real.exp (2 * R)) *
          ((Jb (1/2 + p/4) + ENNReal.ofReal (2 * Real.exp R)) * (Jb (1/2 + p/4) + ENNReal.ofReal (2 * Real.exp R)))) := by
      intro y
      induction y using OnePoint.rec with
      | infty => simp [dK, dKr, ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
      | coe w' =>
        set F : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (|w.re - w'.re| ^ (-(1/2 + p/4))) *
          ENNReal.ofReal (|w.im - w'.im| ^ (-(1/2 + p/4))) with hF
        have hFm : Measurable F :=
          ((meas_pw _ w'.re).comp Complex.measurable_re).mul ((meas_pw _ w'.im).comp Complex.measurable_im)
        calc _ ≤ ∫⁻ q, ENNReal.ofReal (Real.exp R ^ p * eps n ^ (1 - p/2)) * F (zC q.1 q.2) ∂(boxC R) := by
              refine lintegral_mono_ae ?_
              filter_upwards [off_axes w' R, boxC_mem R] with q hq hq2
              have h := grad_err hp hp2 (eps_pos n) (hb q.1) hq.1 hq.2
              have hE : ENNReal.ofReal (Real.exp (-q.2)) ≤ ENNReal.ofReal (Real.exp R) :=
                ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hq2.1]))
              rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (Real.exp_pos _).le,
                ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.ofReal_mul (by positivity), mul_assoc,
                ← ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos R).le (by linarith)]
              refine mul_le_mul' (ENNReal.rpow_le_rpow hE (by linarith)) ?_
              rw [Complex.sub_re, Complex.sub_im] at h
              exact h
          _ ≤ _ := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine mul_le_mul' le_rfl ((zC_box hFm R).trans (mul_le_mul' le_rfl ?_))
              have h1 := pow_box (b := 1/2 + p/4) (by linarith) (Real.exp R) w'.re w'.im
              refine le_trans (le_of_eq (lintegral_congr fun q => ?_)) h1
              simp only [hF, wL_re]
              congr 4
              simp [wL]
    exact key (zeta c)
  fin n := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (Jb_box_ne (by linarith) _) (Jb_box_ne (by linarith) _)))
  lim := eps_pow_lim (by linarith) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (Jb_box_ne (by linarith) _) (Jb_box_ne (by linarith) _)))

end Ell

/-- The kernel 𝓛 on the cylinder is approximated by bounded kernels in L^p on |v| ≤ R, 1 ≤ p < 2. -/
theorem kC_appr {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) (R : ℝ) :
    Appr (boxC R) p kC0 kCr (fun n => |Real.log ((1 + Real.exp R)/eps n + 1)| + |R| / 2 + Real.log 2)
      (fun n => ENNReal.ofReal (2 ^ p * eps n ^ (p/2)) * (ENNReal.ofReal (Real.exp (2 * R)) *
        ((Jb (p/2) + ENNReal.ofReal (2 * Real.exp R)) * ENNReal.ofReal (2 * Real.exp R)))) where
  meas := kC_meas LogQuad.measurable_ker
  measr n := kC_meas (kerR_meas (eps n))
  bdd := kCr_bound R
  err n c := by
    have e : ∀ q : Circ × ℝ, kC0 q c - kCr n q c =
        (zeta c).elim 0 (LogQuad.ker (zC q.1 q.2)) - (zeta c).elim 0 (kerR (eps n) (zC q.1 q.2)) := by
      intro q; unfold kC0 kCr; ring
    simp only [e]
    generalize zeta c = y
    induction y using OnePoint.rec with
    | infty => simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
    | coe w' =>
      set F : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (|w.re - w'.re| ^ (-(p/2))) with hF
      have hFm : Measurable F := (meas_pw _ w'.re).comp Complex.measurable_re
      calc _ ≤ ∫⁻ q, ENNReal.ofReal (2 ^ p * eps n ^ (p/2)) * F (zC q.1 q.2) ∂(boxC R) := by
            refine lintegral_mono_ae ?_
            filter_upwards [off_axes w' R] with q hq
            rw [← log_err_pow (by linarith) (eps_pos n).le]
            refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by linarith)
            exact ker_sub_kerR (eps_pos n).le fun h => hq.1 (by rw [Complex.sub_re, h, sub_self])
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine mul_le_mul' le_rfl ((zC_box hFm R).trans (mul_le_mul' le_rfl ?_))
            have h1 : ∫⁻ q, F (wL q) ∂(box (Real.exp R)) = ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (|q.1 - w'.re| ^ (-(p/2))) * 1
                ∂(box (Real.exp R)) := lintegral_congr fun q => by simp only [hF, wL_re, mul_one]
            rw [h1]
            unfold box
            rw [lintegral_prod_mul (meas_pw (p/2) w'.re).aemeasurable aemeasurable_const, lintegral_const, one_mul,
              Measure.restrict_apply_univ, Real.volume_Icc]
            refine mul_le_mul' (pow_interval (by linarith) _ w'.re) (le_of_eq ?_)
            congr 1; ring
  fin n := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (Jb_box_ne (by linarith) _) ENNReal.ofReal_ne_top))
  lim := eps_pow_lim (by linarith) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (Jb_box_ne (by linarith) _) ENNReal.ofReal_ne_top))

/-- 1/2 minus an approximated kernel. -/
theorem Appr.half {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {lam : Measure X} {p : ℝ} {k : X → Y → ℝ}
    {kr : ℕ → X → Y → ℝ} {B : ℕ → ℝ} {η : ℕ → ℝ≥0∞} (h : Appr lam p k kr B η) :
    Appr lam p (fun x y => 1 / 2 - k x y) (fun n x y => 1 / 2 - kr n x y) (fun n => 1 / 2 + B n) η where
  meas := measurable_const.sub h.meas
  measr n := measurable_const.sub (h.measr n)
  bdd n := by
    filter_upwards [h.bdd n] with x hx y
    refine (abs_sub _ _).trans (add_le_add (le_of_eq ?_) (hx y))
    norm_num
  err n y := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (h.err n y)
    rw [show 1 / 2 - k x y - (1 / 2 - kr n x y) = -(k x y - kr n x y) by ring, abs_neg]
  fin := h.fin
  lim := h.lim

/-! ### Convergence in L^p on the cylinder -/

/-- Weak convergence on the cylinder with its two ends implies L^p convergence of the integrals of kernels whose approximations
are continuous on the sphere. -/
theorem cyl_tendsto {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsFiniteMeasure lam] {p : ℝ} (hp : 1 ≤ p)
    {m : ℕ → Measure Cyl} [∀ L, IsFiniteMeasure (m L)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun L => sph (m L)) atTop (𝓝 (sph m₀))) {k : X → Cyl → ℝ} {kr : ℕ → X → Cyl → ℝ} {B : ℕ → ℝ}
    {η : ℕ → ℝ≥0∞} (ha : Appr lam p k kr B η) {g : ℕ → X → OnePoint ℂ → ℝ} (hg : ∀ n x, Continuous (g n x))
    (hk : ∀ n x c, kr n x c = g n x (zeta c)) :
    Tendsto (fun L => ∫⁻ x, ENNReal.ofReal |∫ c, k x c ∂(m L) - ∫ c, k x c ∂m₀| ^ p ∂lam) atTop (𝓝 0) := by
  have hmass : Tendsto (fun L => (sph (m L)).mass) atTop (𝓝 (sph m₀).mass) := h.mass
  obtain ⟨C, hC⟩ := hmass.bddAbove_range
  have h1 : ∀ L, m L univ ≤ ((C ⊔ (sph m₀).mass : NNReal) : ℝ≥0∞) := fun L => by
    rw [← sph_univ, ← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 ((hC (mem_range_self L)).trans le_sup_left)
  have h2 : m₀ univ ≤ ((C ⊔ (sph m₀).mass : NNReal) : ℝ≥0∞) := by
    rw [← sph_univ, ← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 le_sup_right
  refine ha.tendsto hp ENNReal.coe_ne_top h1 h2 fun n => ae_of_all _ fun x => ?_
  have h4 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h) (BoundedContinuousFunction.mkOfCompact ⟨g n x, hg n x⟩)
  have h5 : ∀ (μ : Measure Cyl) [IsFiniteMeasure μ], ∫ y, g n x y ∂(μ.map zeta) = ∫ c, kr n x c ∂μ := fun μ _ => by
    rw [integral_map zeta_meas.aemeasurable (hg n x).aestronglyMeasurable]
    simp only [hk]
  have h6 : Tendsto (fun L => ∫ y, g n x y ∂((m L).map zeta)) atTop (𝓝 (∫ y, g n x y ∂(m₀.map zeta))) := h4
  rw [h5 m₀] at h6
  exact h6.congr fun L => h5 (m L)

/-- Two kernels that agree away from the source. -/
structure Off (k k' : Circ × ℝ → Cyl → ℝ) : Prop where
  meas : Measurable fun s : (Circ × ℝ) × Cyl => k s.1 s.2
  eq : ∀ q c, c ≠ .inl q → k q c = k' q c

theorem Off.ae_eq {k k' : Circ × ℝ → Cyl → ℝ} (h : Off k k') (μ : Measure Cyl) [IsFiniteMeasure μ] (R : ℝ) :
    ∀ᵐ q ∂(boxC R), ∫ c, k q c ∂μ = ∫ c, k' q c ∂μ := by
  filter_upwards [ne_src_ae μ R] with q hq
  exact integral_congr_ae (hq.mono fun c hc => h.eq q c hc)

theorem Off.unif {k k' : Circ × ℝ → Cyl → ℝ} (h : Off k k')
    (h' : ∀ p : ℝ, 1 ≤ p → p < 2 → ∀ R : ℝ, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ c, ∫⁻ q, ENNReal.ofReal |k' q c| ^ p ∂(boxC R) ≤ M) :
    Unif boxC k := by
  refine ⟨h.meas, fun p hp hp2 R => ?_⟩
  obtain ⟨M, hM, hM'⟩ := h' p hp hp2 R
  refine ⟨M, hM, fun c => le_trans (le_of_eq (lintegral_congr_ae ?_)) (hM' c)⟩
  filter_upwards [ne_src c R] with q hq
  rw [h.eq q c hq]

theorem off_log : Off (fun q => kerCyl q.1 q.2) kC0 := ⟨kerCyl_meas, fun _ _ h => kerCyl_eq h⟩

theorem off_dC₁ : Off (fun q => dC₁ q.1 q.2) (ks eV) := by
  refine ⟨?_, fun q c _ => dC₁_eq q c⟩
  simp only [dC₁_eq]
  exact ks_meas eV_cont

theorem dC₂_self (q : Circ × ℝ) : dC₂ q.1 q.2 (.inl q) = 0 := by
  change kH (q.1 - q.1) (q.2 - q.2) = 0
  unfold kH
  rw [sub_self q.2, Real.sinh_zero, zero_div]

theorem off_dC₂ : Off (fun q => dC₂ q.1 q.2) (fun q c => 1 / 2 - ks eH q c) := by
  refine ⟨?_, fun q c h => dC₂_eq h⟩
  have h1 : (fun s : (Circ × ℝ) × Cyl => dC₂ s.1.1 s.1.2 s.2) =
      {s : (Circ × ℝ) × Cyl | s.2 ≠ .inl s.1}.indicator fun s => 1 / 2 - ks eH s.1 s.2 := by
    funext s
    by_cases h : s.2 ≠ .inl s.1
    · rw [indicator_of_mem (show s ∈ {s : (Circ × ℝ) × Cyl | s.2 ≠ .inl s.1} from h)]
      exact dC₂_eq h
    · rw [indicator_of_notMem (show s ∉ {s : (Circ × ℝ) × Cyl | s.2 ≠ .inl s.1} from h), not_not.1 h]
      exact dC₂_self s.1
  rw [h1]
  exact (measurable_const.sub (ks_meas eH_cont)).indicator ne_src_meas

theorem unif_kC : Unif boxC fun q => kerCyl q.1 q.2 := off_log.unif fun _ hp hp2 R => (kC_appr hp hp2 R).unif hp
theorem unif_dC₁ : Unif boxC fun q => dC₁ q.1 q.2 :=
  off_dC₁.unif fun _ hp hp2 R => (ks_appr eV_cont eV_le hp hp2 R).unif hp
theorem unif_dC₂ : Unif boxC fun q => dC₂ q.1 q.2 :=
  off_dC₂.unif fun _ hp hp2 R => (ks_appr eH_cont eH_le hp hp2 R).half.unif hp

section Conv
variable {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) {m : ℕ → Measure Cyl} [∀ L, IsFiniteMeasure (m L)] {m₀ : Measure Cyl}
  [IsFiniteMeasure m₀] (h : Tendsto (fun L => sph (m L)) atTop (𝓝 (sph m₀)))

theorem Off.tendsto {k k' : Circ × ℝ → Cyl → ℝ} (ho : Off k k') {R : ℝ}
    (h' : Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |∫ c, k' q c ∂(m L) - ∫ c, k' q c ∂m₀| ^ p ∂(boxC R)) atTop (𝓝 0)) :
    Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |∫ c, k q c ∂(m L) - ∫ c, k q c ∂m₀| ^ p ∂(boxC R)) atTop (𝓝 0) := by
  refine h'.congr fun L => lintegral_congr_ae ?_
  filter_upwards [ho.ae_eq (m L) R, ho.ae_eq m₀ R] with q h4 h5
  rw [h4, h5]

include hp hp2 h

theorem kC_tendsto (R : ℝ) : Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |VC (m L) q.1 q.2 - VC m₀ q.1 q.2| ^ p ∂(boxC R))
    atTop (𝓝 0) :=
  off_log.tendsto (cyl_tendsto hp h (kC_appr hp hp2 R)
    (g := fun n q y => y.elim 0 (kerR (eps n) (zC q.1 q.2)) + q.2 / 2 + tauS y)
    (fun n q => ((kerR_cont (eps_pos n) (zC q.1 q.2)).add continuous_const).add tauS_cont) fun _ _ _ => rfl)

theorem dC₁_tendsto (R : ℝ) : Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gC₁ (m L) q.1 q.2 - gC₁ m₀ q.1 q.2| ^ p ∂(boxC R))
    atTop (𝓝 0) :=
  off_dC₁.tendsto (cyl_tendsto hp h (ks_appr eV_cont eV_le hp hp2 R)
    (g := fun n q y => Real.exp (-q.2) * dKr (eV q.1) (eps n) (zC q.1 q.2) y)
    (fun n q => continuous_const.mul (dKr_cont (eV_cont.comp (continuous_const.prodMk continuous_id)) (eV_le q.1) (eps_pos n) _))
    fun _ _ _ => rfl)

theorem dC₂_tendsto (R : ℝ) : Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gC₂ (m L) q.1 q.2 - gC₂ m₀ q.1 q.2| ^ p ∂(boxC R))
    atTop (𝓝 0) :=
  off_dC₂.tendsto (cyl_tendsto hp h (ks_appr eH_cont eH_le hp hp2 R).half
    (g := fun n q y => 1 / 2 - Real.exp (-q.2) * dKr (eH q.1) (eps n) (zC q.1 q.2) y)
    (fun n q => continuous_const.sub
      (continuous_const.mul (dKr_cont (eH_cont.comp (continuous_const.prodMk continuous_id)) (eH_le q.1) (eps_pos n) _)))
    fun _ _ _ => rfl)

end Conv

theorem boxC_eq' (R : ℝ) : boxC R = (volume : Measure (Circ × ℝ)).restrict (univ ×ˢ Icc (-R) R) := by
  unfold boxC
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- A property that holds almost everywhere on all sets |v| ≤ R holds almost everywhere on the cylinder. -/
theorem ae_of_boxC {P : Circ × ℝ → Prop} (h : ∀ n : ℕ, ∀ᵐ q ∂(boxC n), P q) : ∀ᵐ q : Circ × ℝ, P q := by
  have h1 : ∀ n : ℕ, ∀ᵐ q : Circ × ℝ, q ∈ (univ : Set Circ) ×ˢ Icc (-(n:ℝ)) n → P q := fun n => by
    have h2 := h n
    rw [boxC_eq'] at h2
    exact (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)).1 h2
  filter_upwards [ae_all_iff.2 h1] with q hq
  obtain ⟨n, hn⟩ := exists_nat_ge |q.2|
  exact hq n ⟨mem_univ _, abs_le.1 hn⟩

/-- L^p convergence on all sets |v| ≤ R implies L^p convergence along converging translations. -/
theorem boxC_trans {p : ℝ} (hp : 1 ≤ p) {f : ℕ → Circ × ℝ → ℝ} {f₀ : Circ × ℝ → ℝ} (hf : ∀ L, Measurable (f L))
    (hf₀ : Measurable f₀) (h : ∀ L R, ∫⁻ q, ENNReal.ofReal |f L q| ^ p ∂(boxC R) ≠ ⊤)
    (h₀ : ∀ R, ∫⁻ q, ENNReal.ofReal |f₀ q| ^ p ∂(boxC R) ≠ ⊤)
    (hl : ∀ R, Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |f L q - f₀ q| ^ p ∂(boxC R)) atTop (𝓝 0))
    {a : ℕ → ℝ × ℝ} {a₀ : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (R : ℝ) :
    Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |f L (q.1 + ((a L).1 : Circ), q.2 + (a L).2) -
      f₀ (q.1 + (a₀.1 : Circ), q.2 + a₀.2)| ^ p ∂(boxC R)) atTop (𝓝 0) := by
  obtain ⟨A, h1, h2⟩ := trans_bdd ha
  have hm : ∀ r : ℝ, MeasurableSet (univ ×ˢ Icc (-r) r : Set (Circ × ℝ)) := fun r => MeasurableSet.univ.prod measurableSet_Icc
  have key : ∀ b : ℝ × ℝ, |b.2| ≤ A → ∀ q ∈ (univ ×ˢ Icc (-R) R : Set (Circ × ℝ)),
      ((b.1 : Circ), b.2) + q ∈ (univ ×ˢ Icc (-(R + A)) (R + A) : Set (Circ × ℝ)) := by
    intro b hb q hq
    have a2 := abs_le.1 hb
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -(R + A) ≤ b.2 + q.2; linarith [hq.2.1]
    · change b.2 + q.2 ≤ R + A; linarith [hq.2.2]
  have hc : Continuous fun b : ℝ × ℝ => ((b.1 : Circ), b.2) :=
    ((AddCircle.continuous_mk' (2 * π)).comp continuous_fst).prodMk continuous_snd
  have hi : (volume : Measure (Circ × ℝ)).IsAddLeftInvariant :=
    inferInstanceAs ((volume : Measure Circ).prod (volume : Measure ℝ)).IsAddLeftInvariant
  have h3 := trans_tendsto (μ := (volume : Measure (Circ × ℝ))) hp hf hf₀ (hm R) (hm (R + A))
    (fun L => by rw [← boxC_eq']; exact h L _) (by rw [← boxC_eq']; exact h₀ _) (by rw [← boxC_eq']; exact hl _)
    (a := fun L => (((a L).1 : Circ), (a L).2)) (a₀ := ((a₀.1 : Circ), a₀.2)) ((hc.tendsto a₀).comp ha)
    (fun L => key _ (h1 L).2) (key _ h2.2)
  rw [boxC_eq']
  refine h3.congr fun L => lintegral_congr fun q => ?_
  rw [add_comm _ q, add_comm _ q]
  rfl
end Grad

/-- **(5.2) for Δ > 1, convergence in W^{1,p}_loc.**  Weak convergence on the cylinder with its two ends implies that the
potentials and both components of their gradients converge in L^p on every set |v| ≤ R, 1 ≤ p < 2, also along converging
translations. -/
theorem grad_circ {m : ℕ → Measure Cyl} [∀ L, IsFiniteMeasure (m L)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun L => sph (m L)) atTop (𝓝 (sph m₀))) {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2)
    {a : ℕ → ℝ × ℝ} {a₀ : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (R : ℝ) :
    Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |VC (m L) (q.1 + ((a L).1 : Circ)) (q.2 + (a L).2) -
        VC m₀ (q.1 + (a₀.1 : Circ)) (q.2 + a₀.2)| ^ p ∂(boxC R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gC₁ (m L) (q.1 + ((a L).1 : Circ)) (q.2 + (a L).2) -
        gC₁ m₀ (q.1 + (a₀.1 : Circ)) (q.2 + a₀.2)| ^ p ∂(boxC R)) atTop (𝓝 0) ∧
      Tendsto (fun L => ∫⁻ q, ENNReal.ofReal |gC₂ (m L) (q.1 + ((a L).1 : Circ)) (q.2 + (a L).2) -
        gC₂ m₀ (q.1 + (a₀.1 : Circ)) (q.2 + a₀.2)| ^ p ∂(boxC R)) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Grad.boxC_trans hp (f := fun L q => VC (m L) q.1 q.2) (f₀ := fun q => VC m₀ q.1 q.2)
      (fun L => Grad.unif_kC.pot_meas _) (Grad.unif_kC.pot_meas _) (fun L R => Grad.unif_kC.pot_ne _ hp hp2 R)
      (Grad.unif_kC.pot_ne _ hp hp2) (Grad.kC_tendsto hp hp2 h) ha R
  · exact Grad.boxC_trans hp (f := fun L q => gC₁ (m L) q.1 q.2) (f₀ := fun q => gC₁ m₀ q.1 q.2)
      (fun L => Grad.unif_dC₁.pot_meas _) (Grad.unif_dC₁.pot_meas _) (fun L R => Grad.unif_dC₁.pot_ne _ hp hp2 R)
      (Grad.unif_dC₁.pot_ne _ hp hp2) (Grad.dC₁_tendsto hp hp2 h) ha R
  · exact Grad.boxC_trans hp (f := fun L q => gC₂ (m L) q.1 q.2) (f₀ := fun q => gC₂ m₀ q.1 q.2)
      (fun L => Grad.unif_dC₂.pot_meas _) (Grad.unif_dC₂.pot_meas _) (fun L R => Grad.unif_dC₂.pot_ne _ hp hp2 R)
      (Grad.unif_dC₂.pot_ne _ hp hp2) (Grad.dC₂_tendsto hp hp2 h) ha R

/-- At almost every point of the cylinder the integrals of the kernel and of both components of its gradient converge
absolutely. -/
theorem int_circ (μ : Measure Cyl) [IsFiniteMeasure μ] : ∀ᵐ q : Circ × ℝ,
    Integrable (kerCyl q.1 q.2) μ ∧ Integrable (dC₁ q.1 q.2) μ ∧ Integrable (dC₂ q.1 q.2) μ := by
  refine Grad.ae_of_boxC fun n => ?_
  filter_upwards [Grad.unif_kC.int_box μ n, Grad.unif_dC₁.int_box μ n, Grad.unif_dC₂.int_box μ n] with q h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The potential on the cylinder and both components of its gradient are in L^p on every set |v| ≤ R, 1 ≤ p < 2. -/
theorem memLp_circ (μ : Measure Cyl) [IsFiniteMeasure μ] {p : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) (R : ℝ) :
    ∫⁻ q, ENNReal.ofReal |VC μ q.1 q.2| ^ p ∂(boxC R) < ⊤ ∧ ∫⁻ q, ENNReal.ofReal |gC₁ μ q.1 q.2| ^ p ∂(boxC R) < ⊤ ∧
      ∫⁻ q, ENNReal.ofReal |gC₂ μ q.1 q.2| ^ p ∂(boxC R) < ⊤ :=
  ⟨(Grad.unif_kC.pot_ne μ hp hp2 R).lt_top, (Grad.unif_dC₁.pot_ne μ hp hp2 R).lt_top, (Grad.unif_dC₂.pot_ne μ hp hp2 R).lt_top⟩

#print axioms grad_circ
#print axioms int_circ
#print axioms memLp_circ

end XXZ.AnnalsGibbs.TBA.Lim
