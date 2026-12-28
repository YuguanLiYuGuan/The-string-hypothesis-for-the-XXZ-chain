import StringsIX.OpSegChildren
import StringsIX.XiPath

/-! Finite consequences of the inversion estimates for the actual
ordered sums. Every nonzero endpoint used below follows from the
nonvanishing of the two child products. Small ξ then implies that
the additional parent denominator C is nonzero. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open AnnalsGibbs.Inversion
set_option maxHeartbeats 1100000
variable {q h : ℕ → ℂ} {i k j : ℕ} {δ : ℝ}

theorem factors_ne (hp : p q h i j ≠ 0) :
    (A q h i j ≠ 0 ∧ B q h i j ≠ 0) ∧ (h i ≠ 0 ∧ h j ≠ 0) := by
  rwa [p,div_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at hp

theorem endpoints_ne (hp : p q h i j ≠ 0) :
    (q i ≠ 0 ∧ q j ≠ 0) ∧ (q (i+1) ≠ 0 ∧ q (j+1) ≠ 0) := by
  obtain ⟨ha,hb⟩ := (factors_ne hp).1
  simp only [A,B,F,mul_ne_zero_iff] at ha hb
  exact ⟨ha.1,hb.1⟩

theorem conditions_of_p (hik : i < k) (hkj : k < j)
    (hl : p q h i k ≠ 0) (hr : p q h k j ≠ 0) : Conditions q h i k j := by
  obtain ⟨⟨hi,hk⟩,hi',hk'⟩ := endpoints_ne hl
  obtain ⟨⟨_,hj⟩,_,hj'⟩ := endpoints_ne hr
  exact ⟨hik,hkj,hi,hi',hk,hk',hj,hj',(factors_ne hl).2.1,(factors_ne hl).2.2,
    (factors_ne hr).2.2,(factors_ne hl).1.2,(factors_ne hr).1.1⟩

theorem quotients_ne (hp : p q h i j ≠ 0) : Z q h i j ≠ 0 ∧ W q h i j ≠ 0 := by
  obtain ⟨⟨_,hj⟩,hi',_⟩ := endpoints_ne hp
  rw [← mul_ne_zero_iff,ZW h hi' hj]
  exact hp

theorem C_ne (s : Conditions q h i k j) (hx : 1 - xi q h i k j ≠ 0) :
    C q h i j ≠ 0 := by
  have he : h k * C q h i j ≠ 0 := by
    rw [C_product s]
    exact mul_ne_zero (mul_ne_zero s.bik s.akj) hx
  exact (mul_ne_zero_iff.mp he).2

theorem p_near {z : ℂ} (hp : ‖z-1‖ ≤ δ) (hd : δ ≤ 1/2) : z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (bounds hp hd).1)

theorem actual_close (hik : i < k) (hkj : k < j)
    (hl : ‖p q h i k - 1‖ ≤ δ) (hr : ‖p q h k j - 1‖ ≤ δ)
    (hp : ‖p q h i j - 1‖ ≤ δ) (hd : δ ≤ 1/2) : Close (xi q h i k j) δ :=
  ⟨_,_,_,quadratic (conditions_of_p hik hkj (p_near hl hd) (p_near hr hd)),hl,hr,hp⟩

theorem actual_dichotomy (hik : i < k) (hkj : k < j)
    (hl : ‖p q h i k - 1‖ ≤ δ) (hr : ‖p q h k j - 1‖ ≤ δ)
    (hp : ‖p q h i j - 1‖ ≤ δ) (hd : δ ≤ 1/2) :
    ‖xi q h i k j‖ ≤ 8 * δ^2 ∨ ‖1 - xi q h i k j‖ ≤ 8*δ :=
  dichotomy (quadratic (conditions_of_p hik hkj (p_near hl hd) (p_near hr hd))) hl hr hp hd

theorem actual_small (hik : i < k) (hkj : k < j)
    (hl : ‖p q h i k - 1‖ ≤ δ) (hr : ‖p q h k j - 1‖ ≤ δ)
    (hp : ‖p q h i j - 1‖ ≤ δ) (hd : δ ≤ 1/2)
    (he : 8*δ < ‖1 - xi q h i k j‖) :
    ‖xi q h i k j‖ ≤ 8 * δ^2 ∧
    ‖aL q h i k j‖ ≤ δ + 16*δ^2 ∧ ‖aR q h i k j‖ ≤ δ + 16*δ^2 ∧
    Z q h i j ≠ 0 ∧ W q h i j ≠ 0 ∧ C q h i j ≠ 0 ∧
    Z q h i k = (1 + aL q h i k j) / (1 + aL q h i k j / Z q h i j) ∧
    W q h k j = (1 + aR q h i k j) / (1 + aR q h i k j / W q h i j) := by
  have s := conditions_of_p hik hkj (p_near hl hd) (p_near hr hd)
  have hx := (actual_dichotomy hik hkj hl hr hp hd).resolve_right he.not_ge
  have hδ := (norm_nonneg _).trans hp
  have hc := C_ne s (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) he))
  obtain ⟨ha,hb⟩ := (factors_ne (p_near hp hd)).1
  obtain ⟨hz,hw⟩ := quotients_ne (p_near hp hd)
  refine ⟨hx,?_,?_,hz,hw,hc,Z_child s ha hc,W_child s hb hc⟩
  · simpa only [← left_child s,add_sub_cancel_left] using side hl hd hx
  · simpa only [← right_child s,add_sub_cancel_left] using side hr hd hx

/-- The finite difference read from the first term of A. The scale
is rL in the manuscript. The correction log |Z| is retained. -/
theorem log_difference (hp : p q h i j ≠ 0) (s : ℝ) :
    Real.log ‖q j‖ / s - Real.log ‖q (i+1)‖ / s =
      Real.log ‖A q h i j / h i‖ / s - Real.log ‖Z q h i j‖ / s := by
  obtain ⟨⟨ha,_⟩,hi,_⟩ := factors_ne hp
  obtain ⟨⟨_,hj⟩,hi',_⟩ := endpoints_ne hp
  rw [Z,norm_div,norm_div,norm_mul,norm_mul,
    Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hi),
    Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hi'))
      (mul_ne_zero (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hj)),
    Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hi'),
    Real.log_mul (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hj)]
  ring

theorem log_C (s : Conditions q h i k j) (hx : 1 - xi q h i k j ≠ 0) (t : ℝ) :
    Real.log ‖C q h i j‖ / t =
      Real.log ‖B q h i k‖ / t + Real.log ‖A q h k j‖ / t -
        Real.log ‖h k‖ / t + Real.log ‖1 - xi q h i k j‖ / t := by
  have he := congrArg (fun z : ℂ => Real.log ‖z‖) (C_product s)
  simp only [norm_mul] at he
  have hl := norm_ne_zero_iff.mpr s.bik
  have hr := norm_ne_zero_iff.mpr s.akj
  rw [Real.log_mul (norm_ne_zero_iff.mpr s.hk) (norm_ne_zero_iff.mpr (C_ne s hx)),
    Real.log_mul (mul_ne_zero hl hr) (norm_ne_zero_iff.mpr hx),Real.log_mul hl hr] at he
  linear_combination (t⁻¹) * he

#print axioms XXZ.StringsIX.Segment.log_difference
#print axioms XXZ.StringsIX.Segment.log_C
#print axioms XXZ.StringsIX.Segment.conditions_of_p
#print axioms XXZ.StringsIX.Segment.actual_close
#print axioms XXZ.StringsIX.Segment.actual_dichotomy
#print axioms XXZ.StringsIX.Segment.actual_small
end XXZ.StringsIX.Segment
end
