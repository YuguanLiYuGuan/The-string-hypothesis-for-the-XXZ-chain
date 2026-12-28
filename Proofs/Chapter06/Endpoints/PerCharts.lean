import AFZCount
import AFYGeometry

/-! Real coordinates for the excluded points of the centre space.
A single factor y per site clears the growth at either infinite end.
On the circle we use representatives in (0,2π]. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.EndChart
open Main Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000

private def origin {s c : ℂ → ℂ} (E : Set ℝ) (hs : Differentiable ℂ s)
    (hc : Differentiable ℂ c) : EndChart s c E where
  y := id
  scale := fun _ => 1
  ss := fun a z => s (z/2+a)
  cc := fun a z => c (z/2+a)
  scale_an := analyticAt_const
  scale_ne := fun _ _ => one_ne_zero
  ss_an := fun _ => (hs.comp (by fun_prop : Differentiable ℂ fun z : ℂ => z/2+_)).analyticAt _
  cc_an := fun _ => (hc.comp (by fun_prop : Differentiable ℂ fun z : ℂ => z/2+_)).analyticAt _
  ss_eq := fun _ _ _ => (one_mul _).symm
  cc_eq := fun _ _ _ => (one_mul _).symm

private def reciprocal : EndChart id (fun _ => 1) {0} where
  y := fun x => x⁻¹
  scale := id
  ss := fun a z => 1/2+a*z
  cc := fun _ => id
  scale_an := analyticAt_id
  scale_ne := fun x hx => Complex.ofReal_ne_zero.mpr (inv_ne_zero hx)
  ss_an := fun _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  cc_an := fun _ => analyticAt_id
  ss_eq := by
    intro a x hx
    have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    simp only [id_eq,Complex.ofReal_inv]
    field_simp
  cc_eq := fun _ _ _ => (mul_one _).symm

private def shifted (p : ℝ) : EndChart Complex.sin Complex.cos {x | Real.sin x = 0} where
  y := fun x => x-p
  scale := fun _ => 1
  ss := fun a z => Complex.sin ((z+p)/2+a)
  cc := fun a z => Complex.cos ((z+p)/2+a)
  scale_an := analyticAt_const
  scale_ne := fun _ _ => one_ne_zero
  ss_an := fun _ => by fun_prop
  cc_an := fun _ => by fun_prop
  ss_eq := fun _ _ _ => by simp
  cc_eq := fun _ _ _ => by simp

private def left : EndChart Complex.sinh Complex.cosh {0} where
  y := fun x => Real.exp (x/2)
  scale := id
  ss := fun a z => (Complex.exp a*z^2 - Complex.exp (-a))/2
  cc := fun a z => (Complex.exp a*z^2 + Complex.exp (-a))/2
  scale_an := analyticAt_id
  scale_ne := fun _ _ => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  ss_an := fun _ => by fun_prop
  cc_an := fun _ => by fun_prop
  ss_eq := by
    intro a x _
    rw [id_eq,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.sinh,
      ← mul_div_assoc,mul_sub,sq,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    ring_nf
  cc_eq := by
    intro a x _
    rw [id_eq,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.cosh,
      ← mul_div_assoc,mul_add,sq,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    ring_nf

private def right : EndChart Complex.sinh Complex.cosh {0} where
  y := fun x => Real.exp (-(x/2))
  scale := id
  ss := fun a z => (Complex.exp a - Complex.exp (-a)*z^2)/2
  cc := fun a z => (Complex.exp a + Complex.exp (-a)*z^2)/2
  scale_an := analyticAt_id
  scale_ne := fun _ _ => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  ss_an := fun _ => by fun_prop
  cc_an := fun _ => by fun_prop
  ss_eq := by
    intro a x _
    rw [id_eq,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.sinh,← mul_div_assoc,mul_sub,sq,← Complex.exp_add,← Complex.exp_add,
      ← Complex.exp_add,← Complex.exp_add]
    ring_nf
  cc_eq := by
    intro a x _
    rw [id_eq,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.cosh,← mul_div_assoc,mul_add,sq,← Complex.exp_add,← Complex.exp_add,
      ← Complex.exp_add,← Complex.exp_add]
    ring_nf

def ratChart : Fin 2 → EndChart id (fun _ => 1) {0} :=
  ![origin _ differentiable_id (differentiable_const 1),reciprocal]

def circChart : Fin 3 → EndChart Complex.sin Complex.cos {x | Real.sin x = 0} :=
  ![origin _ Complex.differentiable_sin Complex.differentiable_cos,shifted π,shifted (2*π)]

def planeChart : Fin 3 → EndChart Complex.sinh Complex.cosh {0} :=
  ![origin _ Complex.differentiable_sinh Complex.differentiable_cosh,left,right]

theorem rat_y (i : Fin 2) : (ratChart i).y = rationalCoord i := by fin_cases i <;> rfl
theorem circ_y (i : Fin 3) : (circChart i).y = circleCoord i := by fin_cases i <;> rfl
theorem plane_y (i : Fin 3) : (planeChart i).y = hyperbolicCoord i := by fin_cases i <;> rfl

theorem rat_cont (i : Fin 2) (u v : ℝ) (h : ∀ x ∈ Icc u v, x ∉ ({0} : Set ℝ)) :
    ContinuousOn (ratChart i).y (Icc u v) := by
  fin_cases i
  · exact continuousOn_id
  · exact continuousOn_id.inv₀ h

theorem circ_cont (i : Fin 3) (u v : ℝ) (_ : ∀ x ∈ Icc u v, x ∉ {x | Real.sin x = 0}) :
    ContinuousOn (circChart i).y (Icc u v) := by
  fin_cases i
  · exact continuousOn_id
  · exact continuousOn_id.sub continuousOn_const
  · exact continuousOn_id.sub continuousOn_const

theorem plane_cont (i : Fin 3) (u v : ℝ) (_ : ∀ x ∈ Icc u v, x ∉ ({0} : Set ℝ)) :
    ContinuousOn (planeChart i).y (Icc u v) := by
  fin_cases i
  · exact continuousOn_id
  · change ContinuousOn (fun x : ℝ => Real.exp (x/2)) _
    fun_prop
  · change ContinuousOn (fun x : ℝ => Real.exp (-(x/2))) _
    fun_prop

theorem rat_ne (i : Fin 2) {b : ℂ} (hb : b.im ≠ 0) : (ratChart i).ss b 0 ≠ 0 := by
  fin_cases i
  · change (0:ℂ)/2+b ≠ 0
    simpa using (show b ≠ 0 from fun h => hb (h ▸ rfl))
  · change (1:ℂ)/2+b*0 ≠ 0
    norm_num

theorem circ_ne (i : Fin 3) {b : ℂ} (hb : b.im ≠ 0) : (circChart i).ss b 0 ≠ 0 := by
  have h (p : ℝ) : Complex.sin (((p:ℂ)/2)+b) ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hz
    apply hb
    simpa using congrArg Complex.im hk
  fin_cases i
  · change Complex.sin ((0:ℂ)/2+b) ≠ 0
    simpa using h 0
  · change Complex.sin (((0:ℂ)+π)/2+b) ≠ 0
    simpa using h π
  · change Complex.sin (((0:ℂ)+((2*π:ℝ):ℂ))/2+b) ≠ 0
    simpa using h (2*π)

theorem plane_ne (i : Fin 3) {b : ℂ} (hb : Complex.sinh b ≠ 0) :
    (planeChart i).ss b 0 ≠ 0 := by
  fin_cases i
  · change Complex.sinh ((0:ℂ)/2+b) ≠ 0
    simpa using hb
  · change (Complex.exp b*(0:ℂ)^2 - Complex.exp (-b))/2 ≠ 0
    simp [Complex.exp_ne_zero]
  · change (Complex.exp b - Complex.exp (-b)*(0:ℂ)^2)/2 ≠ 0
    simp [Complex.exp_ne_zero]

private theorem pick_origin (δ : ℝ) (hδ : 0 < δ) :
    ∃ u v, u < v ∧ ∀ x ∈ Icc u v, x ≠ 0 ∧ x ∉ ({0} : Set ℝ) ∧ 0 < |x| ∧ |x| ≤ δ := by
  refine ⟨δ/2,δ,by linarith,fun x hx => ?_⟩
  have h := (half_pos hδ).trans_le hx.1
  rw [abs_of_pos h]
  exact ⟨h.ne',h.ne',h,hx.2⟩

theorem rat_window (i : Fin 2) (e : Bdry) :
    (ratChart i).Window (rational.centres e) (fun x => x ≠ 0) := by
  constructor
  · rw [rat_y]; exact rationalCoord_injective i
  · refine Eventually.of_forall fun δ x _ hp _ hx => ?_
    obtain rfl : x = 0 := hx
    fin_cases i
    · change 0 < |(0:ℝ)| at hp
      simp at hp
    · change 0 < |(0:ℝ)⁻¹| at hp
      simp at hp
  · intro δ hδ
    fin_cases i
    · exact pick_origin δ hδ
    · refine ⟨δ⁻¹,δ⁻¹+1,by linarith,fun x hx => ?_⟩
      have h := (inv_pos.mpr hδ).trans_le hx.1
      refine ⟨h.ne',h.ne',?_⟩
      change 0 < |x⁻¹| ∧ |x⁻¹| ≤ δ
      rw [abs_of_pos (inv_pos.mpr h)]
      exact ⟨inv_pos.mpr h,inv_le_of_inv_le₀ hδ hx.1⟩

theorem plane_window (i : Fin 3) (α : ℝ) (e : Bdry) :
    (planeChart i).Window ((hyperbolic α).centres e) (fun x => x ≠ 0) := by
  constructor
  · rw [plane_y]; exact hyperbolicCoord_injective i
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with δ hδ x _ hp hle hx
    obtain rfl : x = 0 := hx
    have hδ' : δ < 1 := hδ
    fin_cases i
    · change 0 < |(0:ℝ)| at hp
      simp at hp
    · change |Real.exp (0/2)| ≤ δ at hle
      exact hδ'.not_ge (by simpa using hle)
    · change |Real.exp (-(0/2))| ≤ δ at hle
      exact hδ'.not_ge (by simpa using hle)
  · intro δ hδ
    let M := 2*|Real.log δ|+1
    have hm : 0 < M := by unfold M; positivity
    have hs : -M/2 ≤ Real.log δ := by unfold M; linarith [neg_le_abs (Real.log δ)]
    fin_cases i
    · exact pick_origin δ hδ
    · refine ⟨-M-1,-M,by linarith,fun x hx => ?_⟩
      have h := hx.2.trans_lt (neg_neg_of_pos hm)
      refine ⟨h.ne,h.ne,?_⟩
      change 0 < |Real.exp (x/2)| ∧ |Real.exp (x/2)| ≤ δ
      rw [abs_of_pos (Real.exp_pos _)]
      exact ⟨Real.exp_pos _, (Real.exp_le_exp.mpr (by linarith [hx.2] : x/2 ≤ Real.log δ)).trans_eq
        (Real.exp_log hδ)⟩
    · refine ⟨M,M+1,by linarith,fun x hx => ?_⟩
      have h := hm.trans_le hx.1
      refine ⟨h.ne',h.ne',?_⟩
      change 0 < |Real.exp (-(x/2))| ∧ |Real.exp (-(x/2))| ≤ δ
      rw [abs_of_pos (Real.exp_pos _)]
      exact ⟨Real.exp_pos _, (Real.exp_le_exp.mpr (by linarith [hx.1] : -(x/2) ≤ Real.log δ)).trans_eq
        (Real.exp_log hδ)⟩

private theorem circ_safe (i : Fin 3) (x : ℝ) (h : 0 < |(circChart i).y x|)
    (hπ : |(circChart i).y x| < π) : Real.sin x ≠ 0 := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi h hπ).ne'
  have hn : Real.sin ((circChart i).y x) ≠ 0 := by
    rcases le_total 0 ((circChart i).y x) with ht|ht
    · rwa [abs_of_nonneg ht] at hs
    · rwa [abs_of_nonpos ht,Real.sin_neg,neg_ne_zero] at hs
  fin_cases i
  · exact hn
  · change Real.sin (x - π) ≠ 0 at hn
    rwa [Real.sin_sub_pi,neg_ne_zero] at hn
  · change Real.sin (x - 2*π) ≠ 0 at hn
    rwa [Real.sin_sub_two_pi] at hn

theorem circ_window (i : Fin 3) (Δ : ℝ) (e : Bdry) :
    (circChart i).Window ((trigonometric Δ).centres e)
      (fun x => 0 < x ∧ x < 2*π ∧ x ≠ π) := by
  constructor
  · rw [circ_y]; exact circleCoord_injective i
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with δ hδ x _ hp hle
    exact circ_safe i x hp (hle.trans_lt hδ)
  · intro δ hδ
    let d := min δ (π/2)
    have hd : 0 < d := lt_min hδ (half_pos Real.pi_pos)
    have hπ : d < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hvalid (k : Fin 3) (x : ℝ) (h : 0 < |(circChart k).y x|)
        (hle : |(circChart k).y x| ≤ d) : (circChart k).valid δ x :=
      ⟨circ_safe k x h (hle.trans_lt hπ),h,hle.trans (min_le_left _ _)⟩
    fin_cases i
    · refine ⟨d/2,d,by linarith,fun x hx => ?_⟩
      have hx₀ := (half_pos hd).trans_le hx.1
      have hx₁ := hx.2.trans_lt hπ
      refine ⟨⟨hx₀, by linarith, hx₁.ne⟩,hvalid 0 x ?_ ?_⟩
      · exact abs_pos.mpr hx₀.ne'
      · change |x| ≤ d
        rw [abs_of_pos hx₀]; exact hx.2
    · refine ⟨π+d/2,π+d,by linarith,fun x hx => ?_⟩
      have hx₁ : π < x := by linarith [hx.1]
      have hx₂ : x < 2*π := by linarith [hx.2]
      refine ⟨⟨Real.pi_pos.trans hx₁,hx₂,hx₁.ne'⟩,hvalid 1 x ?_ ?_⟩
      · exact abs_pos.mpr (sub_pos.mpr hx₁).ne'
      · change |x-π| ≤ d
        rw [abs_of_pos (sub_pos.mpr hx₁)]
        linarith [hx.2]
    · refine ⟨2*π-d,2*π-d/2,by linarith,fun x hx => ?_⟩
      have hx₁ : π < x := by linarith [hx.1]
      have hx₂ : x < 2*π := by linarith [hx.2]
      refine ⟨⟨Real.pi_pos.trans hx₁,hx₂,hx₁.ne'⟩,hvalid 2 x ?_ ?_⟩
      · exact abs_pos.mpr (sub_neg.mpr hx₂).ne
      · change |x-2*π| ≤ d
        rw [abs_of_neg (sub_neg.mpr hx₂)]
        linarith [hx.1]

#print axioms rat_window
#print axioms circ_window
#print axioms plane_window
#print axioms rat_ne
#print axioms circ_ne
#print axioms plane_ne
end XXZ.AnnalsGibbs.TBA.Bridge.Six.EndChart
end
