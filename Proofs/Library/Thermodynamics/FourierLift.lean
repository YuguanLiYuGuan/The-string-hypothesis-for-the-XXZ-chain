import XXZ.PhaseFourSiteStripData
import XXZ.PhaseFourFourierLog
import XXZ.FcSitesShifts

/-! Step 70 (10). Each polynomial root gives two lifts even at the
two ramification values. Taking an angular difference removes every
angle-independent term before any limit is taken. -/
noncomputable section
open Complex Polynomial MeasureTheory
open scoped Real ComplexConjugate
namespace XXZ.Step70.Harmonic
open Step37 Angles Fusion
attribute [local instance] period

def pointOf (z : ℂ) : Cylinder :=
  ((2*fcShift z).re, ((2*fcShift z).im : CircleAngle))

theorem point_spec (z : ℂ) : cylinder (pointOf z).1 (pointOf z).2 = z := by
  simp only [pointOf,cylinder_coe,re_add_im]
  rw [mul_div_cancel_left₀ _ two_ne_zero,FcWronskian.s,fcShift_spec]

def lifts (P : ℂ[X]) : Multiset Cylinder :=
  P.roots.bind fun z => {pointOf z,-pointOf z}

theorem card_lifts (P : ℂ[X]) : (lifts P).card = 2*P.natDegree := by
  have h : P.roots.card = P.natDegree :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  rw [←h,lifts]
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_bind,ih];omega

theorem wave_neg (y : ℝ) (ψ : CircleAngle) :
    wave (-y) (-ψ) = (wave y ψ)⁻¹ := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective ψ
  change wave (-y) (-(r:CircleAngle)) = (wave y r)⁻¹
  rw [←AddCircle.coe_neg,wave_coe,wave_coe,←Complex.exp_neg]
  push_cast
  congr 1;ring

theorem wave_norm (x : ℝ) (θ : CircleAngle) : ‖wave x θ‖ = Real.exp x := by
  simp [wave,Complex.norm_exp]
theorem wave_ne (x : ℝ) (θ : CircleAngle) : wave x θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [wave_norm];exact (Real.exp_pos _).ne')

theorem separate {x y : ℝ} (h : x ≠ y) (θ ψ : CircleAngle) :
    wave x θ - wave y ψ ≠ 0 := by
  intro he
  have hn := congrArg norm (sub_eq_zero.mp he)
  rw [wave_norm,wave_norm] at hn
  exact h (Real.exp_injective hn)

theorem factors (x y : ℝ) (θ ψ : CircleAngle) :
    cylinder x θ - cylinder y ψ =
    (wave x θ - wave y ψ)*(wave x θ-wave (-y) (-ψ))/(4*wave x θ) := by
  rw [Fusion.cylinder,Fusion.cylinder,wave_neg]
  have h := wave_ne x θ
  have h' := wave_ne y ψ
  field_simp
  ring

def slope (x : ℝ) (w : Cylinder) (b : CircleAngle) : ℂ :=
  Real.exp (-|x-w.1|)*fourier 1 (b-w.2)

theorem slope_norm (x : ℝ) (w : Cylinder) (b : CircleAngle) :
    ‖slope x w b‖ = Real.exp (-|x-w.1|) := by
  rw [slope,norm_mul,unitary,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem slope_small {x : ℝ} {w : Cylinder} (h : x ≠ w.1) (b : CircleAngle) :
    ‖slope x w b‖ < 1 := by
  rw [slope_norm,Real.exp_lt_one_iff,neg_neg_iff_pos]
  exact abs_pos.mpr (sub_ne_zero.mpr h)

lemma wave_product (x y : ℝ) (θ ψ : CircleAngle) :
    wave x θ * wave y ψ = wave (x+y) (θ+ψ) := by
  simp only [wave,ofReal_add,exp_add,AddCircle.toCircle_add,Circle.coe_mul]
  ring

theorem slope_eq (x : ℝ) (w : Cylinder) (b θ : CircleAngle) :
    slope x w b * fourier 1 θ = wave (-|x-w.1|) (θ+b-w.2) := by
  rw [slope,mul_assoc,←shift,show b-w.2+θ=θ+b-w.2 by abel,fourier_one,wave,
    ofReal_exp]

theorem wave_conj (x : ℝ) (θ : CircleAngle) : conj (wave x θ) = wave x (-θ) := by
  rw [wave,wave,map_mul,←fourier_one,←fourier_one,conjugate,←ofReal_exp,conj_ofReal]

theorem wave_log (x : ℝ) (w : Cylinder) (he : x ≠ w.1) (b θ : CircleAngle) :
    (Real.log ‖wave x (θ+b) - wave w.1 w.2‖ : ℂ) =
      (max x w.1:ℝ) + kernel (slope x w b) θ := by
  have hw : ∀ (r : ℝ) (φ : CircleAngle) (u : ℂ), u ≠ 0 →
      Real.log ‖wave r φ * u‖ = r + Real.log ‖u‖ := by
    intro r φ u hu
    rw [norm_mul,wave_norm,Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hu),
      Real.log_exp]
  unfold kernel
  rw [slope_eq]
  rcases lt_or_gt_of_ne he with h|h
  · rw [abs_of_neg (sub_neg.mpr h),neg_neg,max_eq_right h.le,norm_sub_rev]
    have hu : wave w.1 w.2 - wave x (θ+b) =
        wave w.1 w.2*(1-wave (x-w.1) (θ+b-w.2)) := by
      rw [mul_sub,mul_one,wave_product,add_sub_cancel,add_sub_cancel]
    have hv := right_ne_zero_of_mul (hu ▸ separate h.ne' w.2 (θ+b))
    rw [hu,hw _ _ _ hv, ofReal_add]
  · rw [abs_of_pos (sub_pos.mpr h),max_eq_left h.le]
    have hu : wave x (θ+b) - wave w.1 w.2 =
        wave x (θ+b)*(1-conj (wave (-(x-w.1)) (θ+b-w.2))) := by
      rw [mul_sub,mul_one,wave_conj,wave_product,neg_sub,add_sub_cancel,neg_sub,add_sub_cancel]
    have hv := right_ne_zero_of_mul (hu ▸ separate h.ne' (θ+b) w.2)
    rw [hu,hw _ _ _ hv,←map_one (starRingEnd ℂ),←map_sub,norm_conj,ofReal_add,map_one]

end XXZ.Step70.Harmonic
end
