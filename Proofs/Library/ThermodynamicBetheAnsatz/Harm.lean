import AnnalsGibbs.ClaudeTBAGapD
import AnnalsGibbs.ClaudeTBAEqP
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
The functions I_D of (3.16) and (4.28) exist: the explicit integral JD is harmonic in the strip.  It is half the imaginary part
of the holomorphic function w ↦ ∫ Φ(κ) (1 - e^{-iκw})/(iκ) dκ.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric Complex InnerProductSpace
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Smooth

/-- (1 - e^{-iκw})/(iκ), equal to w at κ = 0. -/
def primK (κ : ℝ) (w : ℂ) : ℂ := if κ = 0 then w else (1 - cexp (-(κ * w * I))) / (κ * I)

theorem primK_zero (κ : ℝ) : primK κ 0 = 0 := by unfold primK; split_ifs <;> simp

theorem primK_deriv (κ : ℝ) (w : ℂ) : HasDerivAt (primK κ) (cexp (-(κ * w * I))) w := by
  by_cases h : κ = 0
  · subst h
    have e : primK 0 = id := by funext w; simp [primK]
    rw [e]
    simpa using hasDerivAt_id w
  · have hκ : (κ : ℂ) ≠ 0 := by exact_mod_cast h
    have e : primK κ = fun w => (1 - cexp (-(κ * w * I))) / (κ * I) := by funext w; exact ite_eq_right h
    rw [e]
    have h1 : HasDerivAt (fun w : ℂ => -(κ * w * I)) (-(κ * I)) w := by
      have h2 := (hasDerivAt_id w).const_mul (-(κ * I) : ℂ)
      rw [mul_one] at h2
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change -((κ:ℂ) * w * I) = -(κ * I) * w
      ring
    refine ((h1.cexp.const_sub 1).div_const _).congr_deriv ?_
    field_simp

theorem primK_meas (w : ℂ) : Measurable fun κ : ℝ => primK κ w := by
  unfold primK
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem primK_le {b κ : ℝ} {w : ℂ} (hw : |w.im| ≤ b) : ‖primK κ w‖ ≤ 2 * Real.cosh (b * κ) * ‖w‖ := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hw
  have hc : Convex ℝ {w : ℂ | |w.im| ≤ b} := by
    have : {w : ℂ | |w.im| ≤ b} = Complex.imLm ⁻¹' (Icc (-b) b) := by ext w; simp [abs_le]
    rw [this]
    exact (convex_Icc _ _).linear_preimage _
  have h1 := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := primK κ) (f' := fun w => cexp (-(κ * w * I))) (C := 2 * Real.cosh (b * κ))
    (fun v _ => (primK_deriv κ v).hasDerivWithinAt) (fun v hv => by rw [norm_wave]; exact exp_le_cosh hv)
    (show (0:ℂ) ∈ {w : ℂ | |w.im| ≤ b} by simpa using hb) (show w ∈ {w : ℂ | |w.im| ≤ b} from hw)
  rwa [primK_zero, sub_zero, sub_zero] at h1

/-- The primitive of 2π times the continuation. -/
def primF (Φ : ℝ → ℂ) (w : ℂ) : ℂ := ∫ κ : ℝ, Φ κ * primK κ w

variable {Φ : ℝ → ℂ} {b : ℝ}

theorem primF_deriv (hΦ : Decay b Φ) {w₀ : ℂ} (hw : |w₀.im| < b) : HasDerivAt (primF Φ) (∫ κ : ℝ, Φ κ * cexp (-(κ * w₀ * I))) w₀ := by
  have hb : 0 < b := (abs_nonneg _).trans_lt hw
  have hs : {w : ℂ | |w.im| < b} ∈ 𝓝 w₀ :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hw
  have hm : ∀ w, AEStronglyMeasurable (fun κ : ℝ => Φ κ * primK κ w) volume := fun w => hΦ.1.mul (primK_meas w).aestronglyMeasurable
  have hi : Integrable fun κ : ℝ => Φ κ * primK κ w₀ := by
    refine (hΦ.2.const_mul (2 * ‖w₀‖)).mono' (hm w₀) (Eventually.of_forall fun κ => ?_)
    rw [norm_mul]
    calc ‖Φ κ‖ * ‖primK κ w₀‖ ≤ ‖Φ κ‖ * (2 * Real.cosh (b * κ) * ‖w₀‖) := by gcongr; exact primK_le hw.le
      _ = _ := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ) (x₀ := w₀) (s := {w : ℂ | |w.im| < b})
    (F := fun w (κ : ℝ) => Φ κ * primK κ w) (F' := fun w (κ : ℝ) => Φ κ * cexp (-(κ * w * I)))
    (bound := fun κ => 2 * (Real.cosh (b * κ) * ‖Φ κ‖)) hs (Eventually.of_forall hm) hi (meas_wave hΦ.1 w₀)
    (Eventually.of_forall fun κ w h1 => ?_) (hΦ.2.const_mul _) (Eventually.of_forall fun κ w _ => (primK_deriv κ w).const_mul _)).2
  rw [norm_mul, norm_wave]
  calc ‖Φ κ‖ * Real.exp (κ * w.im) ≤ ‖Φ κ‖ * (2 * Real.cosh (b * κ)) := by gcongr; exact exp_le_cosh (le_of_lt h1)
    _ = _ := by ring

theorem primF_real (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ)) (x : ℝ) : (primF Φ x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  unfold primF
  have e1 : starRingEnd ℂ (∫ κ : ℝ, Φ κ * primK κ x) = ∫ κ : ℝ, starRingEnd ℂ (Φ κ * primK κ x) :=
    (integral_conj (𝕜 := ℂ) (f := fun κ : ℝ => Φ κ * primK κ x)).symm
  rw [e1, ← integral_neg_eq_self (fun κ : ℝ => Φ κ * primK κ x) volume]
  refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
  beta_reduce
  rw [map_mul, ← hs]
  congr 1
  unfold primK
  by_cases h : κ = 0
  · rw [ite_eq_left h, ite_eq_left (neg_eq_zero.2 h), conj_ofReal]
  · rw [ite_eq_right h, ite_eq_right (neg_ne_zero.2 h), map_div₀, map_sub, map_one, ← Complex.exp_conj]
    simp only [map_neg, map_mul, conj_ofReal, conj_I, ofReal_neg]
    rw [show -(-(κ:ℂ) * x * I) = -(κ * x * -I) by ring, show -(κ:ℂ) * I = κ * -I by ring]

/-- The function with the vertical derivative π C_{y/π} X is half the imaginary part of the primitive. -/
theorem mulS_im (hΦ : Decay b Φ) (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ)) (x : ℝ) {y : ℝ} (hy : |y| < b) :
    (mulS Φ y x).re = (primF Φ (x + y * I)).im / 2 := by
  have h1 := prim_eq (Φ := Φ) (x := x) hΦ hs (J := fun y : ℝ => (primF Φ (x + y * I)).im / 2)
    (by beta_reduce; rw [ofReal_zero, zero_mul, add_zero, primF_real hs, zero_div]) (fun v hv => ?_) hy
  · rw [← h1, ofReal_re]
  · have h2 : HasDerivAt (fun v : ℝ => (x : ℂ) + v * I) I v := by
      simpa using ((hasDerivAt_id v).ofReal_comp.mul_const I).const_add (x : ℂ)
    have h3 := (primF_deriv hΦ (w₀ := x + v * I) (by simpa using hv)).comp_of_eq v h2 rfl
    have h4 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt v h3).div_const 2
    refine h4.congr_deriv ?_
    rw [mulC_real hΦ hs hv.le, ofReal_re]
    unfold fext
    have e : ((2 * π : ℝ) : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [e, re_ofReal_mul, Complex.imCLM_apply, Complex.mul_I_im]
    generalize (∫ κ : ℝ, Φ κ * cexp (-(κ * (x + v * I) * I))).re = A
    have := Real.pi_ne_zero
    field_simp

theorem mulS_harmonic (hΦ : Decay b Φ) (hs : ∀ κ, Φ (-κ) = starRingEnd ℂ (Φ κ)) :
    HarmonicOnNhd (fun w : ℂ => (mulS Φ w.im w.re).re) {w | |w.im| < b} := by
  intro w₀ hw
  have ho : IsOpen {w : ℂ | |w.im| < b} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have h1 : DifferentiableOn ℂ (primF Φ) {w : ℂ | |w.im| < b} := fun w hw => (primF_deriv hΦ hw).differentiableAt.differentiableWithinAt
  have h2 : AnalyticAt ℂ (fun w => primF Φ w / 2) w₀ := (h1.analyticAt (ho.mem_nhds hw)).div_const
  refine (harmonicAt_congr_nhds ?_).2 (AnalyticAt.harmonicAt_im h2)
  filter_upwards [ho.mem_nhds hw] with w hw
  have h3 := mulS_im hΦ hs w.re (y := w.im) hw
  rw [re_add_im] at h3
  rw [h3]
  simp

end XXZ.AnnalsGibbs.TBA.Smooth

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth
variable {α : ℝ}

theorem XDf_congr {F G : ℕ → ℝ → ℝ} {j : ℕ} (h : ∀ i, 1 ≤ i → i ≤ j → F i = G i) : XDf α F j = XDf α G j := by
  funext x
  unfold XDf fDf
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [h (i+1) (by omega) (by omega)]

/-- **The functions I_{D_j} of (4.28) exist.**  For the solution of (4.22) at any b, z and every row j of a table the
explicit integral JD is harmonic for |y| < πc_j, zero for y = 0, and has the normal derivative π X_{D_j}(x) there. -/
theorem exists_I {Λ : ℕ∞} (hL : IsLen α Λ) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) :
    HarmonicOnNhd (fun w : ℂ => JD α (hE Λ α b z) j w.re w.im) {w | |w.im| < π * (row α j).c} ∧
    (∀ x, JD α (hE Λ α b z) j x 0 = 0) ∧
    ∀ x, HasDerivAt (JD α (hE Λ α b z) j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0 := by
  have hr := eq_reg hL b z
  have hJ := eq_prim_J hL b z
  have e := XDh_eq hL hr h1 h2
  have hX := (ft_XDf hL h1 h2 (hr.upto h2) 0).1
  have hd : Decay (π * (row α j).c) (XDh α (hE Λ α b z) j) := by
    rw [e]; exact XD_decay hL h1 h2 (hr.upto h2) (hr.ft j h1 h2)
  have hb : 0 < π * (row α j).c := mul_pos Real.pi_pos (hL.c_pos h1 h2)
  refine ⟨mulS_harmonic hd (by rw [e]; exact ft_symm _), hJ.zero j h1 h2, fun x => ?_⟩
  refine (hJ.deriv j h1 h2 x 0 (by rwa [abs_zero])).congr_deriv ?_
  have hXi : Integrable (ft (XDf α (hE Λ α b z) j)) := by
    rw [← e]
    refine hd.2.mono' hd.1 (Eventually.of_forall fun κ => ?_)
    have h3 := Real.one_le_cosh (π * (row α j).c * κ)
    have h4 := norm_nonneg (XDh α (hE Λ α b z) j κ)
    nlinarith
  have h3 : mulC (XDh α (hE Λ α b z) j) 0 x = XDf α (hE Λ α b z) j x := by
    rw [mulC_real hd (by rw [e]; exact ft_symm _) (by rw [abs_zero]; exact hb.le), ofReal_zero, zero_mul, add_zero, e, fext_ft hX hXi x, ofReal_re]
  rw [h3, ofReal_re]
  have h4 : ∀ i : ℕ, 1 ≤ i → i ≤ j → hE Λ α b z i = (hole α b z i).fn := fun i hi hj =>
    eq_holes hL b z hi (le_trans (by exact_mod_cast hj) h2)
  exact congrArg (π * ·) (congrFun (XDf_congr h4) x)

#print axioms mulS_harmonic
#print axioms exists_I
end XXZ.AnnalsGibbs.TBA.Ang
end
