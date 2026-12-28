import XXZ.Paper93BHRLines

/-! The same recovery formula controls all coefficients on the
ordered site polydisc and all columns of the inverse Jacobian. -/
noncomputable section
open Matrix Set Real
open scoped Matrix.Norms.Operator
namespace XXZ.Paper93B.HR
open Step33 Step37 FcWronskian Step61.Site Step65.Det Step65.Station
variable {n : ℕ} {x b B c : ℝ} {w : Index n → ℂ}

private theorem control_gap (hb : 0 ≤ b) (hc : Step65.Orbits.cost x ≤ B)
    (hd : 0 < GB.gap n x) :
    Step65.Station.control n 1 x b (min 1 (GB.gap n x)) ≤ exp (b*B*n)*max 1 (GB.gap n x)⁻¹ := by
  have he : (min 1 (GB.gap n x))⁻¹ = max 1 (GB.gap n x)⁻¹ := by
    rcases le_total 1 (GB.gap n x) with h|h
    · rw [min_eq_left h,inv_one,max_eq_left (inv_le_one_of_one_le₀ h)]
    rw [min_eq_right h,max_eq_right ((one_le_inv₀ hd).mpr h)]
  rw [Step65.Station.control,pow_one,div_eq_mul_inv,he,mul_right_comm b]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc hb) (Nat.cast_nonneg _))) (le_max_of_le_left zero_le_one)

set_option maxHeartbeats 900000 in
private theorem columns (hn : 1 ≤ n) (hx : x ∈ Ioo (-2:ℝ) 2) (he : x ∉ GB.exceptions n)
    (hc : 0 < c) (hc' : c ≤ 1) (hb : b = 212 - log c)
    {P : Formula n} (hP : UnscaledRead P)
    (hel : ∀ θ, Eligible P (param x) θ)
    (hcu : Step61.Site.Station.Curves P (param x) (c*‖Complex.sinh (param x)‖))
    (hw : site n (Complex.cosh (param x)) w = Polynomial.X^(2*n)) :
    (∀ j, ‖w j‖ ≤ Step65.Station.control n 1 x (5*b+1) (min 1 (GB.gap n x))) ∧
    ∃ D : Isotropic.Square n, J (Complex.cosh (param x)) w * D = 1 ∧
      ∀ i j, ‖D i j‖ ≤ Step65.Station.control n 1 x (5*b+1) (min 1 (GB.gap n x)) := by
  obtain ⟨hd,ha⟩ := GB.gap_bounds hx he
  let d := min 1 (GB.gap n x)
  have hd₀ : 0 < d := lt_min zero_lt_one hd
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hB : 212 ≤ b := by linarith [log_nonpos hc.le hc']
  have hi : (param x).re = 0 := Step65.Ray.pure _
  have hreg := regular_parameter hx he
  rw [param_eq hx] at hreg
  obtain ⟨v,hv,hv'⟩ := physical_line hreg (param_eq hx) hw
  have hm := action hP (hel 0) hv'
  let K := Step65.Station.control n 1 x b d
  have hk : 0 ≤ K := by unfold K Step65.Station.control; positivity
  have hu (θ : FcSite n) (hθ : ∀ s, ‖θ s‖ ≤ 1/8) (j : Index n) :
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (recovered P (param x,θ) j)‖ ≤ K := by
    have ho := Fusion.ordered_bound hP (hel θ) hi (show 0 < d/4 by positivity)
      (by linarith) (fun _ h₁ h₂ => Step65.Station.gap hx ha h₁ h₂) hθ j
    exact (op_le (by positivity) ho).trans (growth hn hx hd₀ hB le_rfl (by positivity))
  have hr := small_radius hc hc' hx
  rw [←hb] at hr
  have hr₁ : c*‖Complex.sinh (param x)‖ ≤ 1 := by
    rw [vertical hx]
    exact (mul_le_of_le_one_left (Step65.Orbits.pos hx).le hc').trans
      (by nlinarith [Step65.Orbits.sq hx])
  constructor
  · obtain ⟨r,ho,hr'⟩ := normalize_column hv hm
    intro j
    exact (value_bound ho (hr' j)).trans
      ((hu 0 (by simp) j).trans (control_le hx (by linarith : 0 ≤ b) hd₀))
  have hR := (exp_pos _).trans_le hr
  obtain ⟨D,hD,hD'⟩ := Step65.Station.right (Step65.Station.direction (K:=fun _ => K) hP hel hR hcu hu hv hm hr₁)
  exact ⟨D,hD,fun i j => (hD' i j).trans (enlarge hn hx hd₀ hr (le_refl K))⟩

/-- No a priori assumption of a physical eigenvalue or a simple solution. -/
theorem regular_entries {I : Set ℝ} (hi : IsCompact I) (hs : I ⊆ Ioo (-2:ℝ) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ I, x ∉ GB.exceptions n →
      ∀ w : Index n → ℂ, site n ((x:ℂ)/2) w = Polynomial.X^(2*n) →
      (∀ j, ‖w j‖ ≤ exp (C*n)*max 1 (GB.gap n x)⁻¹) ∧
      (J ((x:ℂ)/2) w).det ≠ 0 ∧
      ∀ i j, ‖(J ((x:ℂ)/2) w)⁻¹ i j‖ ≤ exp (C*n)*max 1 (GB.gap n x)⁻¹ := by
  obtain ⟨B,hB,hcost⟩ := GB.compact_cost hi hs
  obtain ⟨c,hc,hc',h⟩ := Step61.Site.Station.actual
  let b := 212 - log c
  have hb : 0 ≤ b := by unfold b;linarith [log_nonpos hc.le hc']
  have hB' : 0 ≤ B := by linarith
  refine ⟨(5*b+1)*B,by positivity,?_⟩
  intro n hn x hx he w hw
  have hx' := hs hx
  obtain ⟨hd,ha⟩ := GB.gap_bounds hx' he
  have hp := resume hx' (lt_min zero_lt_one hd) ha
  obtain ⟨P,hP,hu⟩ := h n
  obtain ⟨hel,hcu⟩ := hu _ hp (Step65.Ray.pure _)
  rw [param_eq hx',mul_div_cancel_left₀ _ two_ne_zero] at hw ⊢
  obtain ⟨hw',D,hD,hD'⟩ := columns hn hx' he hc hc' (show b = _ from rfl) hP hel hcu hw
  have hle := control_gap (by positivity : 0 ≤ 5*b+1) (hcost _ hx) hd
  refine ⟨fun j => (hw' j).trans hle,Matrix.det_ne_zero_of_right_inverse hD,?_⟩
  rw [Matrix.inv_eq_right_inv hD]
  exact fun i j => (hD' i j).trans hle

end XXZ.Paper93B.HR
