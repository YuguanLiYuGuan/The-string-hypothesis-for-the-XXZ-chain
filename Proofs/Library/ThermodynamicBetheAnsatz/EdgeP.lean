import AnnalsGibbs.ClaudeTBALineD
import AnnalsGibbs.ClaudeTBAPlC
import AnnalsGibbs.ClaudeTBAPotK
import AnnalsGibbs.ClaudeTBAPotC

/-!
The derivative in the phase of the potentials of root measures (09_segments.tex, 11_resonance.tex), Δ < 1.  The kernel
kV(θ,x) = sin θ/(2(cosh x - cos θ)) is integrable on the cylinder, and sin θ/(2(cosh x - cos θ + ε)) is, as a function of the
source, bounded and continuous on the sphere in the coordinate e^{-x+iθ} with the value zero at the two ends.  So weak convergence
of the measures implies convergence of the derivatives KV in L¹ on bounded sets.  For a Baxter polynomial Q the derivative KV of
its root measure is -Im N⁻¹ Q'/Q, hence an almost everywhere limit of N⁻¹ Q'/Q determines KV of the limit measure.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Seg
open scoped LogQuad

namespace KVl

/-! ### The regularized kernel -/

/-- The kernel sin θ/(2(cosh x - cos θ + ε)); it is kV for ε = 0. -/
def ke (ε : ℝ) (θ : Circ) (x : ℝ) : ℝ :=
  (AddCircle.toCircle θ : ℂ).im / (2 * (Real.cosh x - (AddCircle.toCircle θ : ℂ).re + ε))

theorem ke_zero (θ : Circ) (x : ℝ) : ke 0 θ x = kV θ x := by unfold ke kV; rw [add_zero]

theorem ke_coe (ε θ x : ℝ) : ke ε (θ : Circ) x = Real.sin θ / (2 * (Real.cosh x - Real.cos θ + ε)) := by
  unfold ke
  rw [toCircle_coe, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]

theorem ke_meas (ε : ℝ) : Measurable fun p : Circ × ℝ => ke ε p.1 p.2 := by
  have h1 : Measurable fun p : Circ × ℝ => (AddCircle.toCircle p.1 : ℂ) :=
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)).measurable
  unfold ke
  fun_prop

theorem ke_den (θ : Circ) (x : ℝ) : 0 ≤ Real.cosh x - (AddCircle.toCircle θ : ℂ).re := by
  have h1 := Real.one_le_cosh x
  have h2 := Complex.re_le_norm (AddCircle.toCircle θ : ℂ)
  rw [Circle.norm_coe] at h2
  linarith

theorem ke_den_pos (θ : Circ) {x : ℝ} (hx : x ≠ 0) : 0 < Real.cosh x - (AddCircle.toCircle θ : ℂ).re := by
  have h1 := Real.one_lt_cosh.2 hx
  have h2 := Complex.re_le_norm (AddCircle.toCircle θ : ℂ)
  rw [Circle.norm_coe] at h2
  linarith

theorem ke_im (θ : Circ) : |(AddCircle.toCircle θ : ℂ).im| ≤ 1 := by
  have h2 := Complex.abs_im_le_norm (AddCircle.toCircle θ : ℂ)
  rwa [Circle.norm_coe] at h2

theorem ke_abs {ε : ℝ} (hε : 0 < ε) (θ : Circ) (x : ℝ) : |ke ε θ x| ≤ 1 / (2 * ε) := by
  have h1 := ke_den θ x
  unfold ke
  rw [abs_div, abs_of_pos (show 0 < 2 * (Real.cosh x - (AddCircle.toCircle θ : ℂ).re + ε) by positivity)]
  exact div_le_div₀ zero_le_one (ke_im θ) (by positivity) (by linarith)

/-- The error of the regularization is at most the kernel. -/
theorem ke_err {ε : ℝ} (hε : 0 ≤ ε) (θ : Circ) {x : ℝ} (hx : x ≠ 0) : |kV θ x - ke ε θ x| ≤ |kV θ x| := by
  have h1 := ke_den_pos θ hx
  unfold kV ke
  set a := (AddCircle.toCircle θ : ℂ).im
  set d := Real.cosh x - (AddCircle.toCircle θ : ℂ).re
  have e : a / (2 * d) - a / (2 * (d + ε)) = a / (2 * d) * (ε / (d + ε)) := by
    have h2 : d + ε ≠ 0 := by positivity
    field_simp
    ring
  rw [e, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

/-- The regularized kernels converge to kV off the line x = 0. -/
theorem ke_lim (θ : Circ) {x : ℝ} (hx : x ≠ 0) : Tendsto (fun n => ke (eps n) θ x) atTop (𝓝 (kV θ x)) := by
  have h1 := ke_den_pos θ hx
  rw [← ke_zero]
  have h2 : ContinuousAt (fun ε : ℝ => 2 * (Real.cosh x - (AddCircle.toCircle θ : ℂ).re + ε)) 0 := by fun_prop
  have h4 : ContinuousAt (fun _ : ℝ => (AddCircle.toCircle θ : ℂ).im) 0 := continuousAt_const
  have h3 : ContinuousAt (fun ε : ℝ => ke ε θ x) 0 := h4.div h2 (by rw [add_zero]; positivity)
  exact h3.tendsto.comp eps_lim

/-! ### The coordinate e^{-x+iθ} -/

/-- The regularized kernel as a function of the source on the sphere, z = e^{-x+iθ}. -/
def kS (ε : ℝ) (z : ℂ) (p : OnePoint ℂ) : ℝ :=
  p.elim 0 fun w => (z * starRingEnd ℂ w).im / (‖z - w‖^2 + 2 * ε * (‖z‖ * ‖w‖))

/-- Im(z z̄')/(|z-z'|² + 2ε|z||z'|) is the regularized kernel at the difference of the two points. -/
theorem kS_eq (ε : ℝ) (θ θ' : Circ) (x x' : ℝ) :
    kS ε (zC θ x) (zC θ' x' : OnePoint ℂ) = ke ε (θ - θ') (x - x') := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective θ'
  change kS ε (zC (a : Circ) x) (zC (b : Circ) x' : OnePoint ℂ) = ke ε ((a : Circ) - (b : Circ)) (x - x')
  rw [← AddCircle.coe_sub, ke_coe]
  unfold kS
  rw [OnePoint.elim_some, zC_dist, zC_norm, zC_norm]
  have h1 : (zC (a : Circ) x * starRingEnd ℂ (zC (b : Circ) x')).im = Real.exp (-x-x') * Real.sin (a - b) := by
    rw [zC_coe, zC_coe, Real.sin_sub, show Real.exp (-x-x') = Real.exp (-x) * Real.exp (-x') by rw [← Real.exp_add]; congr 1]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  rw [h1, show Real.exp (-x) * Real.exp (-x') = Real.exp (-x-x') by rw [← Real.exp_add]; congr 1]
  have h2 := (Real.exp_pos (-x-x')).ne'
  rw [show 2 * Real.exp (-x-x') * (Real.cosh (x-x') - Real.cos (a-b)) + 2 * ε * Real.exp (-x-x') =
    Real.exp (-x-x') * (2 * (Real.cosh (x-x') - Real.cos (a-b) + ε)) by ring, mul_div_mul_left _ _ h2]

theorem kS_den {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ≠ 0) (w : ℂ) : 0 < ‖z - w‖^2 + 2 * ε * (‖z‖ * ‖w‖) := by
  have hz' := norm_pos_iff.2 hz
  by_cases hw : w = 0
  · subst hw
    rw [sub_zero, norm_zero, mul_zero, mul_zero, add_zero]
    positivity
  · have hw' := norm_pos_iff.2 hw
    positivity

/-- The regularized kernel is continuous on the sphere. -/
theorem kS_cont {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ≠ 0) : Continuous (kS ε z) := by
  unfold kS
  rw [OnePoint.continuous_iff]
  constructor
  · simp only [OnePoint.elim_infty, OnePoint.elim_some]
    rw [coclosedCompact_eq_cocompact]
    have hn : Tendsto (fun w : ℂ => ‖w‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    have h1 : Tendsto (fun w : ℂ => 4 * ‖z‖ * ‖w‖⁻¹) (cocompact ℂ) (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp hn).const_mul (4 * ‖z‖)
      rw [mul_zero] at this
      exact this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hn.eventually_ge_atTop (2 * ‖z‖)] with w hw
    have hz' := norm_pos_iff.2 hz
    have hw' : 0 < ‖w‖ := by linarith
    have a1 : ‖w‖ / 2 ≤ ‖z - w‖ := by
      have := norm_sub_norm_le w z
      rw [norm_sub_rev] at this
      linarith
    have a2 : |(z * starRingEnd ℂ w).im| ≤ ‖z‖ * ‖w‖ := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
    have a3 : ‖w‖^2 / 4 ≤ ‖z - w‖^2 + 2 * ε * (‖z‖ * ‖w‖) := by
      have : (‖w‖ / 2)^2 ≤ ‖z - w‖^2 := pow_le_pow_left₀ (by positivity) a1 2
      have : 0 ≤ 2 * ε * (‖z‖ * ‖w‖) := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (kS_den hε hz w)]
    calc _ ≤ ‖z‖ * ‖w‖ / (‖w‖^2 / 4) := div_le_div₀ (by positivity) a2 (by positivity) a3
      _ = _ := by field_simp
  · simp only [OnePoint.elim_some]
    have h1 : Continuous fun w : ℂ => (z * starRingEnd ℂ w).im :=
      Complex.continuous_im.comp (continuous_const.mul Complex.continuous_conj)
    have h2 : Continuous fun w : ℂ => ‖z - w‖^2 + 2 * ε * (‖z‖ * ‖w‖) := by fun_prop
    exact h1.div h2 fun w => (kS_den hε hz w).ne'

/-! ### The kernel on the cylinder with its two ends -/

/-- The regularized kernel as a function of the observation point and of the source, zero at the two ends. -/
def kE (ε : ℝ) (q : Circ × ℝ) : Cyl → ℝ := Sum.elim (fun p => ke ε (q.1 - p.1) (q.2 - p.2)) fun _ => 0

/-- A measurable function of two points of the cylinder stays measurable after extension by zero to the ends. -/
theorem ext_meas {f : Circ × ℝ → Circ × ℝ → ℝ} (hf : Measurable fun s : (Circ × ℝ) × (Circ × ℝ) => f s.1 s.2) :
    Measurable fun s : (Circ × ℝ) × Cyl => (Sum.elim (f s.1) (fun _ => 0) s.2 : ℝ) := by
  refine (MeasurableEquiv.prodSumDistrib (Circ × ℝ) (Circ × ℝ) Bool).symm.measurable_comp_iff.1 ?_
  exact measurable_fun_sum hf measurable_const

theorem ke_sm (ε : ℝ) : Measurable fun s : (Circ × ℝ) × (Circ × ℝ) => ke ε (s.1.1 - s.2.1) (s.1.2 - s.2.2) := by
  have h1 : Measurable fun s : (Circ × ℝ) × (Circ × ℝ) => s.1 - s.2 := measurable_fst.sub measurable_snd
  have h2 := (ke_meas ε).comp h1
  exact h2

theorem kE_meas (ε : ℝ) : Measurable fun s : (Circ × ℝ) × Cyl => kE ε s.1 s.2 := by
  have h1 := ext_meas (f := fun q p => ke ε (q.1 - p.1) (q.2 - p.2)) (ke_sm ε)
  exact h1

/-- In the coordinate of the sphere the ends are the points 0 and ∞, where the kernel is zero. -/
theorem kE_sph {ε : ℝ} (q : Circ × ℝ) (c : Cyl) : kE ε q c = kS ε (zC q.1 q.2) (zeta c) := by
  rcases c with p | b
  · exact (kS_eq ε q.1 p.1 q.2 p.2).symm
  · cases b
    · rfl
    · change 0 = (zC q.1 q.2 * starRingEnd ℂ 0).im / _
      rw [map_zero, mul_zero, Complex.zero_im, zero_div]

theorem kE_abs {ε : ℝ} (hε : 0 < ε) (q : Circ × ℝ) (c : Cyl) : |kE ε q c| ≤ 1 / (2 * ε) := by
  rcases c with p | b
  · exact ke_abs hε _ _
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]; positivity

/-- The two ends do not contribute to the integral. -/
theorem kE_int (ε : ℝ) (μ : Measure Cyl) (q : Circ × ℝ) :
    ∫ c, kE ε q c ∂μ = ∫ p, ke ε (q.1 - p.1) (q.2 - p.2) ∂(mC μ) := by
  have h1 : ∫ c, kE ε q c ∂((mC μ).map Sum.inl) = ∫ p, kE ε q (Sum.inl p) ∂(mC μ) := inl_emb.integral_map _
  refine Eq.trans ?_ h1
  rw [mC, inl_emb.map_comap]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun c hc => ?_).symm
  rcases c with p | b
  · exact absurd (mem_range_self p) hc
  · rfl

/-- The vertical derivative as the potential of the kernel on the cylinder with its two ends. -/
theorem KV_eq (μ : Measure Cyl) (θ : Circ) (x : ℝ) : KV μ θ x = ∫ c, kE 0 (θ, x) c ∂μ := by
  rw [kE_int]
  unfold KV
  simp only [ke_zero]

/-- KV is measurable in both variables. -/
theorem KV_meas (μ : Measure Cyl) [IsFiniteMeasure μ] : Measurable fun q : Circ × ℝ => KV μ q.1 q.2 := by
  have h1 : (fun q : Circ × ℝ => KV μ q.1 q.2) = fun q => ∫ c, kE 0 q c ∂μ := funext fun q => KV_eq μ q.1 q.2
  rw [h1]
  exact meas_pot (kE_meas 0) μ

/-! ### The kernel in L¹ -/

open Plane in
/-- The kernels K_c, |c| ≤ 1, have L¹ norm at most one. -/
theorem KK_l1 {c : ℝ} (hc : |c| ≤ 1) : ∫⁻ x, ENNReal.ofReal |KK c x| ≤ 1 := by
  have h1 : ∀ c, 0 ≤ c → c ≤ 1 → ∫⁻ x, ENNReal.ofReal |KK c x| ≤ 1 := by
    intro c h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · simp [KK_zero']
    rcases h1.eq_or_lt with rfl | h1
    · simp [KK_one]
    have h2 := ft_KK (y := c) (by rwa [abs_of_pos h0]) 0
    unfold Plane.ft Sh at h2
    simp only [ite_true, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h2
    rw [integral_complex_ofReal, Complex.ofReal_inj] at h2
    have h3 : ∀ x, |KK c x| = KK c x := fun x => abs_of_pos (KK_pos h0 h1 x)
    simp only [h3]
    rw [← ofReal_integral_eq_lintegral_ofReal (KK_integrable h0 h1) (ae_of_all _ fun x => (KK_pos h0 h1 x).le), h2]
    exact ENNReal.ofReal_le_one.2 h1.le
  rcases le_total 0 c with h | h
  · exact h1 c h ((le_abs_self c).trans hc)
  · have h2 := h1 (-c) (by linarith) ((neg_le_abs c).trans hc)
    simpa only [KK_odd, abs_neg] using h2

/-- ∫ |kV(θ,x)| dx ≤ π for every phase θ. -/
theorem kV_l1 (θ : Circ) : ∫⁻ x, ENNReal.ofReal |kV θ x| ≤ ENNReal.ofReal π := by
  obtain ⟨s, hs, -, h1⟩ := Raw.circ_rep (θ - ((π : ℝ) : Circ))
  have h2 : θ = ((π + s : ℝ) : Circ) := by rw [AddCircle.coe_add, hs]; abel
  have hπ := Real.pi_pos
  have h3 : |s / π| ≤ 1 := by rw [abs_div, abs_of_pos hπ, div_le_one hπ]; exact h1
  have h4 : ∀ x, ENNReal.ofReal |kV θ x| = ENNReal.ofReal π * ENNReal.ofReal |Plane.KK (s/π) x| := fun x => by
    have h5 : Th' x s = -(π * Plane.KK (s/π) x) := by
      unfold Th' Plane.KK
      rw [mul_div_cancel₀ s hπ.ne', mul_assoc 2 π, mul_left_comm 2 π, ← mul_div_assoc, mul_div_mul_left _ _ hπ.ne']
    rw [h2, kV_pi, ← ENNReal.ofReal_mul hπ.le, h5, abs_neg, abs_mul, abs_of_pos hπ]
  simp only [h4]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul_right (KK_l1 h3) _).trans_eq (mul_one _)

theorem kV_meas : Measurable fun p : Circ × ℝ => kV p.1 p.2 := by
  simpa only [ke_zero] using ke_meas 0

/-- The kernel is integrable on the cylinder. -/
theorem kV_fin : ∫⁻ q : Circ × ℝ, ENNReal.ofReal |kV q.1 q.2| ∂((volume : Measure Circ).prod (volume : Measure ℝ)) < ⊤ := by
  have hm : Measurable fun q : Circ × ℝ => ENNReal.ofReal |kV q.1 q.2| := (continuous_abs.measurable.comp kV_meas).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ θ : Circ, ∫⁻ x, ENNReal.ofReal |kV θ x| ≤ ∫⁻ _ : Circ, ENNReal.ofReal π := lintegral_mono kV_l1
    _ = ENNReal.ofReal π * volume (univ : Set Circ) := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The L¹ norm of the error of the regularization with ε = 1/(n+1). -/
def etaV (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ q : Circ × ℝ, ENNReal.ofReal |kV q.1 q.2 - ke (eps n) q.1 q.2| ∂((volume : Measure Circ).prod (volume : Measure ℝ))

theorem ae_ne_zero : ∀ᵐ q : Circ × ℝ ∂((volume : Measure Circ).prod (volume : Measure ℝ)), q.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)

theorem etaV_ne (n : ℕ) : etaV n ≠ ⊤ := by
  refine ne_top_of_le_ne_top kV_fin.ne (lintegral_mono_ae ?_)
  filter_upwards [ae_ne_zero] with q hq
  exact ENNReal.ofReal_le_ofReal (ke_err (eps_pos n).le q.1 hq)

theorem etaV_lim : Tendsto etaV atTop (𝓝 0) := by
  have h1 := tendsto_lintegral_of_dominated_convergence' (μ := (volume : Measure Circ).prod (volume : Measure ℝ))
    (F := fun n (q : Circ × ℝ) => ENNReal.ofReal |kV q.1 q.2 - ke (eps n) q.1 q.2|) (f := fun _ => 0)
    (fun q => ENNReal.ofReal |kV q.1 q.2|) (fun n => ?_) (fun n => ?_) kV_fin.ne ?_
  · rw [lintegral_zero] at h1
    exact h1
  · exact ((continuous_abs.measurable.comp (kV_meas.sub (ke_meas _))).ennreal_ofReal).aemeasurable
  · filter_upwards [ae_ne_zero] with q hq
    exact ENNReal.ofReal_le_ofReal (ke_err (eps_pos n).le q.1 hq)
  · filter_upwards [ae_ne_zero] with q hq
    have h2 := ((ke_lim q.1 hq).const_sub (kV q.1 q.2)).abs
    rw [sub_self, abs_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_zero] at h3

/-- By translation invariance the error is uniform in the source. -/
theorem kE_err (R : ℝ) (n : ℕ) (c : Cyl) : ∫⁻ q, ENNReal.ofReal |kE 0 q c - kE (eps n) q c| ∂(boxC R) ≤ etaV n := by
  rcases c with p | b
  · rw [boxC_eq]
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    have h1 := lintegral_sub_right_eq_self (μ := (volume : Measure Circ).prod (volume : Measure ℝ))
      (fun q : Circ × ℝ => ENNReal.ofReal |kV q.1 q.2 - ke (eps n) q.1 q.2|) p
    refine Eq.trans ?_ h1
    refine lintegral_congr fun q => ?_
    change ENNReal.ofReal |ke 0 (q.1 - p.1) (q.2 - p.2) - ke (eps n) (q.1 - p.1) (q.2 - p.2)| = _
    rw [ke_zero]
    rfl
  · change ∫⁻ q : Circ × ℝ, ENNReal.ofReal |(0:ℝ) - 0| ∂(boxC R) ≤ _
    simp

end KVl

/-- The vertical derivatives of the potentials of weakly convergent measures converge in L¹ on bounded sets. -/
theorem KV_lim {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (m k)) atTop (𝓝 (sph m₀))) (R : ℝ) :
    Tendsto (fun k => ∫⁻ q, ENNReal.ofReal |KV (m k) q.1 q.2 - KV m₀ q.1 q.2| ∂(boxC R)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.mass.bddAbove_range
  have h1 : ∀ k, m k univ ≤ ((C ⊔ (sph m₀).mass : NNReal) : ℝ≥0∞) := fun k => by
    rw [← sph_univ, ← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 ((hC (mem_range_self k)).trans le_sup_left)
  have h2 : m₀ univ ≤ ((C ⊔ (sph m₀).mass : NNReal) : ℝ≥0∞) := by
    rw [← sph_univ, ← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 le_sup_right
  have h3 := pot_tendsto (lam := boxC R) (m := m) (m₀ := m₀) (k := KVl.kE 0) (kr := fun n => KVl.kE (eps n))
    (B := fun n => 1 / (2 * eps n)) ENNReal.coe_ne_top h1 h2 (KVl.kE_meas 0) (fun n => KVl.kE_meas (eps n))
    (fun n => ae_of_all _ fun q c => KVl.kE_abs (eps_pos n) q c) (KVl.kE_err R) KVl.etaV_ne KVl.etaV_lim
    fun n => ae_of_all _ fun q => ?_
  · refine h3.congr fun k => lintegral_congr fun q => ?_
    rw [KVl.KV_eq, KVl.KV_eq]
  · have hg := KVl.kS_cont (eps_pos n) (zC_ne q.1 q.2)
    have h4 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h) (BoundedContinuousFunction.mkOfCompact ⟨_, hg⟩)
    have h5 : ∀ (μ : Measure Cyl) [IsFiniteMeasure μ],
        ∫ p, KVl.kS (eps n) (zC q.1 q.2) p ∂(μ.map zeta) = ∫ c, KVl.kE (eps n) q c ∂μ := fun μ _ => by
      rw [integral_map zeta_meas.aemeasurable hg.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun c => (KVl.kE_sph q c).symm)
    have h6 : Tendsto (fun k => ∫ p, KVl.kS (eps n) (zC q.1 q.2) p ∂((m k).map zeta)) atTop
        (𝓝 (∫ p, KVl.kS (eps n) (zC q.1 q.2) p ∂(m₀.map zeta))) := h4
    rw [h5 m₀] at h6
    exact h6.congr fun k => h5 (m k)

/-! ### The logarithmic derivative of the Baxter polynomial -/

namespace KVl

/-- ½ coth((a+ib)/2) has the imaginary part -sin b/(2(cosh a - cos b)). -/
theorem coth_im {a b : ℝ} (ha : a ≠ 0) :
    (Complex.cosh ((a + b * Complex.I) / 2) * (1/2) / Complex.sinh ((a + b * Complex.I) / 2)).im = -kV (b : Circ) a := by
  set A := a / 2 with hA
  set B := b / 2 with hB
  have e : ((a:ℂ) + b * Complex.I) / 2 = (A:ℂ) + (B:ℂ) * Complex.I := by rw [hA, hB]; push_cast; ring
  have hs : Complex.sinh ((a + b * Complex.I) / 2) =
      ((Real.sinh A * Real.cos B : ℝ) : ℂ) + ((Real.cosh A * Real.sin B : ℝ) : ℂ) * Complex.I := by
    rw [e, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
  have hc : Complex.cosh ((a + b * Complex.I) / 2) * (1/2) =
      ((Real.cosh A * Real.cos B / 2 : ℝ) : ℂ) + ((Real.sinh A * Real.sin B / 2 : ℝ) : ℂ) * Complex.I := by
    rw [e, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
  have h1 := Real.cosh_sq A
  have h2 := Real.sin_sq_add_cos_sq B
  have h3 : Real.cosh a = 2 * Real.sinh A ^ 2 + 1 := by
    rw [show a = 2 * A by rw [hA]; ring, Real.cosh_two_mul]; linarith
  have h4 : Real.cos b = 1 - 2 * Real.sin B ^ 2 := by
    rw [show b = 2 * B by rw [hB]; ring, Real.cos_two_mul]; linarith
  have h5 : Real.sin b = 2 * Real.sin B * Real.cos B := by rw [show b = 2 * B by rw [hB]; ring, Real.sin_two_mul]
  have h6 : 0 < Real.sinh A ^ 2 := by
    have : Real.sinh A ≠ 0 := Real.sinh_ne_zero.2 (by rw [hA]; exact div_ne_zero ha two_ne_zero)
    positivity
  have h7 : 0 < Real.sinh A ^ 2 + Real.sin B ^ 2 := by positivity
  rw [hs, hc, Complex.div_im, Complex.normSq_add_mul_I, kV_coe, h3, h4, h5]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  have h8 : (Real.sinh A * Real.cos B) ^ 2 + (Real.cosh A * Real.sin B) ^ 2 = Real.sinh A ^ 2 + Real.sin B ^ 2 := by
    rw [mul_pow, mul_pow, h1]; linear_combination Real.sinh A ^ 2 * h2
  rw [h8, show 2 * (2 * Real.sinh A ^ 2 + 1 - (1 - 2 * Real.sin B ^ 2)) = 4 * (Real.sinh A ^ 2 + Real.sin B ^ 2) by ring,
    ← sub_div, ← neg_div, div_eq_div_iff h7.ne' (by positivity)]
  linear_combination (-2 * Real.sin B * Real.cos B * (Real.sinh A ^ 2 + Real.sin B ^ 2)) * h1

/-- The logarithmic derivative of one factor of the Baxter polynomial; the factors of the two ends have real ones. -/
theorem facP_dlog {x u : ℝ} {c : ℂ ⊕ Bool} (h : x ≠ Sum.elim Complex.re (fun _ => x + 1) c) :
    DifferentiableAt ℂ (fun w => facP w c) (wL (x, u)) ∧
      (logDeriv (fun w => facP w c) (wL (x, u))).im = -kE 0 ((u : Circ), x) (cylP c) := by
  rcases c with w' | b
  · have h1 : HasDerivAt (fun w : ℂ => (w - w') / 2) (1 / 2) (wL (x, u)) := ((hasDerivAt_id _).sub_const w').div_const 2
    have h2 := h1.csinh
    refine ⟨h2.differentiableAt, ?_⟩
    have h3 : (wL (x, u) - w') / 2 = (((x - w'.re : ℝ) : ℂ) + ((u - w'.im : ℝ) : ℂ) * Complex.I) / 2 := by
      congr 1
      unfold wL
      apply Complex.ext <;> simp
    change (deriv (fun w : ℂ => Complex.sinh ((w - w') / 2)) (wL (x, u)) / Complex.sinh ((wL (x, u) - w') / 2)).im = _
    have h4 : x - w'.re ≠ 0 := sub_ne_zero.2 h
    rw [h2.deriv, h3, coth_im h4, AddCircle.coe_sub, ← ke_zero]
    rfl
  · have h1 : HasDerivAt (fun w : ℂ => cond b (-1) 1 * (w / 2)) (cond b (-1) 1 * (1 / 2)) (wL (x, u)) :=
      ((hasDerivAt_id _).div_const 2).const_mul _
    have h2 := h1.cexp
    refine ⟨h2.differentiableAt, ?_⟩
    change (deriv (fun w : ℂ => Complex.exp (cond b (-1) 1 * (w / 2))) (wL (x, u)) /
      Complex.exp (cond b (-1) 1 * (wL (x, u) / 2))).im = -0
    rw [h2.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    cases b <;> simp

/-- For the measure N⁻¹ Σ_i δ_{r_i} the function KV is a finite sum. -/
theorem KV_rootM (N : ℕ) {n : ℕ} (r : Fin n → Cyl) (θ : Circ) (x : ℝ) :
    KV (rootM N r) θ x = (N:ℝ)⁻¹ * ∑ i, kE 0 (θ, x) (r i) := by
  rw [KV_eq, integral_rootM N r]
  have h1 := (kE_meas 0).comp (measurable_prodMk_left (x := (θ, x)))
  exact h1

end KVl

/-- Off the lines Re w = Re w_i the imaginary part of N⁻¹ Q'/Q is minus the vertical derivative of the potential of the
root measure N⁻¹ Σ_i δ_{w_i}. -/
theorem Qplane_dlog (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {x u : ℝ} (h : ∀ i, x ≠ Sum.elim Complex.re (fun _ => x+1) (r i)) :
    (((N:ℂ))⁻¹ * logDeriv (Qplane r) (wL (x,u))).im = -KV (rootM N (cylP ∘ r)) (u : Circ) x := by
  have h1 := fun i => KVl.facP_dlog (u := u) (h i)
  have h2 : logDeriv (Qplane r) (wL (x, u)) = ∑ i, logDeriv (fun w => facP w (r i)) (wL (x, u)) :=
    logDeriv_fun_prod (fun i _ => (facP_log (u := u) (h i)).1) fun i _ => (h1 i).1
  have h3 : ((N:ℂ))⁻¹ = (((N:ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, h3, Complex.im_ofReal_mul, Complex.im_sum, KVl.KV_rootM, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (h1 i).2

/-! ### The limit -/

namespace KVl

/-- The projection of the line to the circle maps null sets back to null sets. -/
theorem coe_qmp : QuasiMeasurePreserving (fun s : ℝ => (s : Circ)) (volume : Measure ℝ) (volume : Measure Circ) := by
  have hm : Measurable fun s : ℝ => (s : Circ) := (AddCircle.continuous_mk' (2*π)).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  rw [Measure.map_apply hm hA]
  have h1 : (fun s : ℝ => (s : Circ)) ⁻¹' A ⊆
      ⋃ n : ℤ, (fun s : ℝ => (s : Circ)) ⁻¹' A ∩ Ioc (0 + n • (2*π)) (0 + (n+1) • (2*π)) := by
    rw [← inter_iUnion, iUnion_Ioc_add_zsmul (by positivity) 0, inter_univ]
  refine measure_mono_null h1 (measure_iUnion_null fun n => ?_)
  have h2 := (AddCircle.measurePreserving_mk (2*π) (0 + n • (2*π))).measure_preimage hA.nullMeasurableSet
  rw [h0, Measure.restrict_apply (hm hA)] at h2
  rwa [show (0:ℝ) + (n+1) • (2*π) = 0 + n • (2*π) + 2*π by rw [add_smul, one_smul]; ring]

/-- Almost every (θ,x) on the cylinder gives almost every (x,u) on its cover. -/
theorem ae_cover {P : Circ × ℝ → Prop} (h : ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)), P q) :
    ∀ᵐ p : ℝ × ℝ, P (((p.2 : ℝ) : Circ), p.1) := by
  have h1 := (coe_qmp.prodMap (QuasiMeasurePreserving.id (volume : Measure ℝ))).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving
  rw [Measure.volume_eq_prod]
  exact h1.ae h

/-- Along a subsequence the vertical derivatives converge almost everywhere. -/
theorem KV_subseq {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (m k)) atTop (𝓝 (sph m₀))) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ p : ℝ × ℝ, Tendsto (fun k => KV (m (φ k)) ((p.2 : ℝ) : Circ) p.1) atTop (𝓝 (KV m₀ ((p.2 : ℝ) : Circ) p.1)) := by
  obtain ⟨φ, hφ, h1⟩ := ae_subseq (lam := fun i : ℕ => boxC i) (g := fun k (q : Circ × ℝ) => KV (m k) q.1 q.2)
    (g₀ := fun q : Circ × ℝ => KV m₀ q.1 q.2) (fun k => KV_meas _) (KV_meas _) fun i => KV_lim h (i:ℝ)
  refine ⟨φ, hφ, ae_cover (P := fun q => Tendsto (fun k => KV (m (φ k)) q.1 q.2) atTop (𝓝 (KV m₀ q.1 q.2))) ?_⟩
  have h2 : ∀ i : ℕ, ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)), q ∈ (univ ×ˢ Icc (-(i:ℝ)) i : Set (Circ × ℝ)) →
      Tendsto (fun k => KV (m (φ k)) q.1 q.2) atTop (𝓝 (KV m₀ q.1 q.2)) := fun i => by
    have h3 := h1 i
    rw [boxC_eq] at h3
    exact (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)).1 h3
  filter_upwards [ae_all_iff.2 h2] with q hq
  obtain ⟨i, hi⟩ := exists_nat_ge |q.2|
  exact hq i ⟨mem_univ _, abs_le.1 hi⟩

end KVl

/-- If the root measures converge weakly and N⁻¹ Q'/Q → F almost everywhere on D, then the vertical derivative of the potential of
the limit measure is -Im F almost everywhere on D. -/
theorem KV_of_lim {N n : ℕ → ℕ} (r : ∀ k, Fin (n k) → ℂ ⊕ Bool) {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (rootM (N k) (cylP ∘ r k))) atTop (𝓝 (sph m₀))) {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℂ}
    (hF : ∀ᵐ p : ℝ × ℝ, p ∈ D → Tendsto (fun k => ((N k : ℂ))⁻¹ * logDeriv (Qplane (r k)) (wL p)) atTop (𝓝 (F p))) :
    ∀ᵐ p : ℝ × ℝ, p ∈ D → KV m₀ ((p.2 : ℝ) : Circ) p.1 = -(F p).im := by
  obtain ⟨φ, hφ, h1⟩ := KVl.KV_subseq h
  filter_upwards [hF, h1, ae_all_iff.2 fun k => ae_not_rootP (r k)] with p h2 h3 h4 hp
  have h5 := ((Complex.continuous_im.tendsto _).comp ((h2 hp).comp hφ.tendsto_atTop)).neg
  refine tendsto_nhds_unique (h3.congr fun k => ?_) h5
  have h6 := Qplane_dlog (N (φ k)) (r (φ k)) (u := p.2) (h4 (φ k))
  exact (neg_eq_iff_eq_neg.2 h6).symm

#print axioms KV_lim
#print axioms Qplane_dlog
#print axioms KV_of_lim

end XXZ.AnnalsGibbs.TBA.Ang
end
