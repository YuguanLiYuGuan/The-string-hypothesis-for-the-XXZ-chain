import AnnalsGibbs.ClaudeTBAGapA3
import AnnalsGibbs.ClaudeTBAPot

/-!
Small complex increments in the proof of Lemma 4.1 (06_hyperbolic.tex:58-65) and in Section 4.2 (07_thermal.tex:120-123).
With c_r = e^{-r} cos r we have |1+e^{l+v}| ≥ c_r (1+e^l) for real l and |v| ≤ r < π/2.  Hence the second derivative of
R(v) = log(1+e^{l+v}) - h - q v is at most C_r (1-q), and |δq_j| ≤ C'(1-q_j)|δb| for small complex δb, uniformly in the row and in
the rapidity.  Together with the bound for G K (1-q) this controls the perturbation G K δq.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

/-! ### One value of l -/

/-- c_r = e^{-r} cos r. -/
def lowC (r : ℝ) : ℝ := Real.exp (-r) * Real.cos r

/-- C_r = e^r / c_r². -/
def upC (r : ℝ) : ℝ := Real.exp r / lowC r ^ 2

theorem lowC_pos {r : ℝ} (h0 : 0 ≤ r) (hr : r < π/2) : 0 < lowC r :=
  mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩)

theorem upC_pos {r : ℝ} (h0 : 0 ≤ r) (hr : r < π/2) : 0 < upC r := div_pos (Real.exp_pos _) (pow_pos (lowC_pos h0 hr) 2)

/-- |1 + e^{l+v}| ≥ c_r (1 + e^l) for real l and |v| ≤ r < π/2 (06_hyperbolic.tex:59-60). -/
theorem one_add_exp_lower {r : ℝ} (hr : r < π/2) (l : ℝ) {v : ℂ} (hv : ‖v‖ ≤ r) :
    lowC r * (1 + Real.exp l) ≤ ‖1 + Complex.exp (l + v)‖ := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv
  have hre := (abs_le.1 ((Complex.abs_re_le_norm v).trans hv)).1
  have him := (Complex.abs_im_le_norm v).trans hv
  have hc : Real.cos r ≤ Real.cos v.im := by
    rw [← Real.cos_abs v.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) him
  have hc0 : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have h1 : lowC r ≤ 1 := by
    unfold lowC
    exact (mul_le_of_le_one_left hc0.le (Real.exp_le_one_iff.2 (by linarith))).trans (Real.cos_le_one r)
  have h2 : Real.exp (-r) * Real.exp l ≤ Real.exp (l + v.re) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h3 : lowC r * Real.exp l ≤ Real.exp (l + v.re) * Real.cos v.im := by
    unfold lowC
    calc Real.exp (-r) * Real.cos r * Real.exp l = (Real.exp (-r) * Real.exp l) * Real.cos r := by ring
      _ ≤ Real.exp (l + v.re) * Real.cos v.im := mul_le_mul h2 hc hc0.le (Real.exp_pos _).le
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.exp_re]
  simp only [Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
  linarith

theorem mem_strip_of_norm {r : ℝ} (hr : r < π/2) (l : ℝ) {v : ℂ} (hv : ‖v‖ ≤ r) : (l + v : ℂ) ∈ strip := by
  change |((l : ℂ) + v).im| ≤ π/2
  rw [Complex.add_im, Complex.ofReal_im, zero_add]
  exact ((Complex.abs_im_le_norm v).trans hv).trans hr.le

/-- |q'(l+v)| = |e^{l+v}/(1+e^{l+v})²| ≤ C_r (1-q(l)) for |v| ≤ r < π/2. -/
theorem norm_fill_deriv_le {r : ℝ} (hr : r < π/2) (l : ℝ) {v : ℂ} (hv : ‖v‖ ≤ r) :
    ‖Complex.exp (l + v) / (1 + Complex.exp (l + v)) ^ 2‖ ≤ upC r * (1 - fill l) := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv
  have hc := lowC_pos h0 hr
  have he : 0 < 1 + Real.exp l := by positivity
  have h1 := one_add_exp_lower hr l hv
  have h2 : ‖Complex.exp (l + v)‖ ≤ Real.exp r * Real.exp l := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 ((Complex.abs_re_le_norm v).trans hv)).2
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  rw [norm_div, norm_pow, one_sub_fill]
  have h3 : (lowC r * (1 + Real.exp l)) ^ 2 ≤ ‖1 + Complex.exp (l + v)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  calc ‖Complex.exp (l + v)‖ / ‖1 + Complex.exp (l + v)‖ ^ 2
      ≤ (Real.exp r * (1 + Real.exp l)) / (lowC r * (1 + Real.exp l)) ^ 2 := by
        refine div_le_div₀ (by positivity) (h2.trans ?_) (by positivity) h3
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos r).le
    _ = upC r * (1 + Real.exp l)⁻¹ := by unfold upC; field_simp

/-- R(v) = log(1+e^{l+v}) - h(l) - q(l) v. -/
def rest (l : ℝ) (v : ℂ) : ℂ := csoft (l + v) - soft l - fill l * v

theorem hasDerivAt_cfill {w : ℂ} (hw : w ∈ strip) :
    HasDerivAt (fun w => Complex.exp w / (1 + Complex.exp w)) (Complex.exp w / (1 + Complex.exp w) ^ 2) w := by
  have hne := Complex.slitPlane_ne_zero (one_add_exp_slit hw)
  refine ((Complex.hasDerivAt_exp w).div ((Complex.hasDerivAt_exp w).const_add 1) hne).congr_deriv ?_
  congr 1
  ring

/-- The first derivative of R. -/
theorem hasDerivAt_rest {r : ℝ} (hr : r < π/2) (l : ℝ) {v : ℂ} (hv : ‖v‖ ≤ r) :
    HasDerivAt (rest l) (Complex.exp (l + v) / (1 + Complex.exp (l + v)) - fill l) v := by
  have h1 := (hasDerivAt_csoft (mem_strip_of_norm hr l hv)).comp_const_add (l : ℂ) v
  have h2 := (h1.sub_const (soft l : ℂ)).sub ((hasDerivAt_id v).const_mul (fill l : ℂ))
  rw [mul_one] at h2
  exact h2

/-- The second derivative of R. -/
theorem hasDerivAt_rest' {r : ℝ} (hr : r < π/2) (l : ℝ) {v : ℂ} (hv : ‖v‖ ≤ r) :
    HasDerivAt (fun v : ℂ => Complex.exp (l + v) / (1 + Complex.exp (l + v)) - fill l)
      (Complex.exp (l + v) / (1 + Complex.exp (l + v)) ^ 2) v :=
  ((hasDerivAt_cfill (mem_strip_of_norm hr l hv)).comp_const_add (l : ℂ) v).sub_const _

/-- |q(l+v) - q(l)| ≤ C_r (1-q(l)) |v| for real l and complex |v| ≤ r < π/2. -/
theorem fill_increment_le {r : ℝ} (hr : r < π/2) (l : ℝ) {v : ℂ} (hv : ‖v‖ ≤ r) :
    ‖Complex.exp (l + v) / (1 + Complex.exp (l + v)) - fill l‖ ≤ upC r * (1 - fill l) * ‖v‖ := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv
  have h := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hasDerivAt_rest' hr l (mem_closedBall_zero_iff.1 hw)).hasDerivWithinAt)
    (fun w hw => norm_fill_deriv_le hr l (mem_closedBall_zero_iff.1 hw)) (mem_closedBall_self h0) (mem_closedBall_zero_iff.2 hv)
  have e : Complex.exp (l + 0) / (1 + Complex.exp (l + 0)) - fill l = 0 := by
    rw [add_zero, fill]
    push_cast
    exact sub_self _
  rw [e, sub_zero, sub_zero] at h
  exact h

/-- R vanishes to second order: |R(v) - R(w)| ≤ C_r (1-q) r |v-w| and |R(v)| ≤ C_r (1-q) |v|² for |v|, |w| ≤ r < π/2. -/
theorem rest_le {r : ℝ} (hr : r < π/2) (l : ℝ) {v w : ℂ} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖rest l v - rest l w‖ ≤ upC r * (1 - fill l) * r * ‖v - w‖ ∧ ‖rest l v‖ ≤ upC r * (1 - fill l) * ‖v‖ ^ 2 := by
  have h0 : 0 ≤ r := (norm_nonneg v).trans hv
  have hf : 0 ≤ 1 - fill l := sub_nonneg.2 (fill_lt_one l).le
  have key : ∀ {ρ : ℝ}, ρ ≤ r → ∀ {v w : ℂ}, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ →
      ‖rest l v - rest l w‖ ≤ upC r * (1 - fill l) * ρ * ‖v - w‖ := by
    intro ρ hρ v w hv hw
    refine (convex_closedBall (0:ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hasDerivAt_rest hr l ((mem_closedBall_zero_iff.1 hu).trans hρ)).hasDerivWithinAt) (fun u hu => ?_)
      (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 hv)
    have hu' := mem_closedBall_zero_iff.1 hu
    exact (fill_increment_le hr l (hu'.trans hρ)).trans
      (mul_le_mul_of_nonneg_left hu' (mul_nonneg (upC_pos h0 hr).le hf))
  refine ⟨key le_rfl hv hw, ?_⟩
  have h1 := key hv le_rfl (w := 0) (by simp)
  have e : rest l 0 = 0 := by
    unfold rest
    rw [add_zero, csoft_ofReal, sub_self, mul_zero, sub_zero]
  rw [e, sub_zero, sub_zero] at h1
  rw [pow_two, ← mul_assoc]
  exact h1

/-- The tangent inequality h(l+v) ≥ h(l) + q(l) v. -/
theorem soft_tangent (l v : ℝ) : soft l + fill l * v ≤ soft (l + v) := by
  have he : 0 < 1 + Real.exp l := by positivity
  have h := convexOn_exp.2 (mem_univ v) (mem_univ 0) (fill_pos l).le (sub_nonneg.2 (fill_lt_one l).le) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have h1 : fill l * Real.exp v + (1 - fill l) = (1 + Real.exp (l + v)) / (1 + Real.exp l) := by
    rw [one_sub_fill, fill, Real.exp_add]; field_simp; ring
  rw [h1] at h
  have h2 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_div (by positivity) he.ne'] at h2
  unfold soft
  linarith

namespace Table
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (D : Table Ω)

/-- R(v) = h(l+v) - h(l) - q v for l = l⁰ + u(β) and v = u(β') - u(β). -/
def restR (β β' : ℝ) (y : Ω) : ℝ :=
  D.rincr (D.sol β') y - D.rincr (D.sol β) y - D.q β y * (D.sol β' y - D.sol β y)

theorem restR_bm (β β' : ℝ) : BM (D.restR β β') :=
  ((D.rincr_bm (bm_of_bcf _)).sub (D.rincr_bm (bm_of_bcf _))).sub ((D.q_bm β).mul ((bm_of_bcf _).sub (bm_of_bcf _)))

theorem restR_nonneg (β β' : ℝ) (y : Ω) : 0 ≤ D.restR β β' y := by
  have h := soft_tangent (D.l0 y + D.sol β y) (D.sol β' y - D.sol β y)
  rw [show D.l0 y + D.sol β y + (D.sol β' y - D.sol β y) = D.l0 y + D.sol β' y by ring] at h
  unfold restR rincr q
  linarith

/-- v = (β'-β) T + G K R(v) for the increment v = u(β') - u(β). -/
theorem hasSum_increment (β β' : ℝ) (ω : Ω) :
    HasSum (fun n => iter D.κ (D.q β) (fun ω => ∫ y, D.restR β β' y ∂D.κ ω) n ω)
      (D.sol β' ω - D.sol β ω - (β' - β) * D.dens β ω) := by
  set w : Ω → ℝ := fun ω => D.sol β' ω - D.sol β ω - (β' - β) * D.dens β ω
  have hs := bm_of_bcf (D.sol β)
  have hs' := bm_of_bcf (D.sol β')
  have hT := bm_of_bcf (D.dens β)
  have hw : BM w := (hs'.sub hs).sub ((BM.const _).mul hT)
  have hR := D.restR_bm β β'
  have hq := D.q_bm β
  have heq : ∀ ω, w ω = (∫ y, D.restR β β' y ∂D.κ ω) + ∫ y, D.q β y * w y ∂D.κ ω := by
    intro ω
    have h1 := D.sol_eq β ω
    have h2 := D.sol_eq β' ω
    have h3 := D.dens_eq β ω
    have h4 : (∫ y, D.restR β β' y ∂D.κ ω) + ∫ y, D.q β y * w y ∂D.κ ω =
        (∫ y, D.rincr (D.sol β') y ∂D.κ ω) - (∫ y, D.rincr (D.sol β) y ∂D.κ ω) -
          (β' - β) * ∫ y, D.q β y * D.dens β y ∂D.κ ω := by
      rw [← integral_const_mul, ← integral_add (hR.integrable _) ((hq.mul hw).integrable _),
        ← integral_sub ((D.rincr_bm hs').integrable _) ((D.rincr_bm hs).integrable _),
        ← integral_sub (((D.rincr_bm hs').sub (D.rincr_bm hs)).integrable _) (((BM.const _).mul (hq.mul hT)).integrable _)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [restR, w]
      ring
    rw [h4]
    simp only [w]
    linear_combination h2 - h1 - (β' - β) * h3
  have h0 : ∀ ω, 0 ≤ w ω := by
    intro ω
    have h1 := nonpos_of_le D.absorbs (v := fun ω => 0 - w ω) ((BM.const 0).sub hw) (fun ω => ?_) ω
    · linarith
    · have h2 : 0 ≤ ∫ y, D.restR β β' y ∂D.κ ω := integral_nonneg fun y => D.restR_nonneg β β' y
      have h3 : -(∫ y, D.q β y * w y ∂D.κ ω) ≤ ∫ y, max (0 - w y) 0 ∂D.κ ω := by
        rw [← integral_neg]
        refine integral_mono ((hq.mul hw).integrable _).neg ((((BM.const 0).sub hw).max_zero).integrable _) fun y => ?_
        have hq0 := D.q_pos β y
        have hq1 := D.q_lt_one β y
        rcases le_total 0 (w y) with hy | hy
        · exact (neg_nonpos.2 (mul_nonneg hq0.le hy)).trans (le_max_right _ _)
        · refine le_trans ?_ (le_max_left _ _)
          beta_reduce
          nlinarith
      linarith [heq ω]
  exact hasSum_iter D.absorbs hq (fun y => (D.q_pos β y).le) (fun y => (D.q_lt_one β y).le) hw h0 hR.kernel
    (fun ω => integral_nonneg fun y => D.restR_nonneg β β' y) heq ω

end Table

/-! ### The solution of (4.2) near the real axis -/

namespace Model
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (M : Model X μ)

/-- The continuation of l_j(x) to complex b. -/
def lC (z : ℝ) (b : ℂ) (j : ℕ) (x : X) : ℂ := lref z j + (M.table z).csol (4 * π * M.g * b) (j, x)

/-- The filling q = e^l/(1+e^l) at complex b. -/
def qC (z : ℝ) (b : ℂ) (j : ℕ) (x : X) : ℂ := Complex.exp (M.lC z b j x) / (1 + Complex.exp (M.lC z b j x))

/-- The strip |Im b| < ε. -/
def bStrip (ε : ℝ) : Set ℂ := {b | |b.im| < ε}

theorem lC_ofReal (z b : ℝ) (j : ℕ) (x : X) : M.lC z b j x = M.l z b j x := by
  unfold lC l
  rw [show (4 * π * M.g * b : ℂ) = ((M.β b : ℝ) : ℂ) by unfold β; push_cast; ring, ← Table.ofReal_sol]
  push_cast
  rfl

theorem qC_ofReal (z b : ℝ) (j : ℕ) (x : X) : M.qC z b j x = M.q z b j x := by
  unfold qC q fill
  rw [lC_ofReal]
  push_cast
  rfl

/-- The continuation of l_j(x) is holomorphic in a strip about the real b-axis, which is the same for all rows and rapidities. -/
theorem lC_holomorphic (z : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ j x, DifferentiableOn ℂ (fun b => M.lC z b j x) (bStrip ε) := by
  set D := M.table z
  have hg : 0 < 4 * π * M.g := mul_pos (by positivity) M.g_pos
  have hA := D.A_nonneg
  refine ⟨π / 2 / (4 * π * M.g * (D.A + 1)), by positivity, fun j x => ?_⟩
  have hm : MapsTo (fun b : ℂ => 4 * π * M.g * b) (bStrip (π / 2 / (4 * π * M.g * (D.A + 1)))) D.domain := by
    intro b hb
    change |(4 * π * M.g * b : ℂ).im| * D.A < π / 2
    have e : (4 * π * M.g * b : ℂ).im = 4 * π * M.g * b.im := by
      rw [show (4 * π * M.g * b : ℂ) = ((4 * π * M.g : ℝ) : ℂ) * b by push_cast; ring, Complex.im_ofReal_mul]
    rw [e, abs_mul, abs_of_pos hg]
    have h1 : |b.im| * (4 * π * M.g * (D.A + 1)) < π / 2 := (lt_div_iff₀ (by positivity)).1 hb
    nlinarith [mul_nonneg hg.le (abs_nonneg b.im)]
  exact ((D.csol_holomorphic (j, x)).comp ((differentiable_id.const_mul _).differentiableOn) hm).const_add _

/-- |l_j(x;b) - l_j(x;b')| ≤ 4πg |b-b'| a_j(x) for complex b, b'. -/
theorem norm_lC_sub_le (z : ℝ) (b b' : ℂ) (n : ℕ) (x : X) :
    ‖M.lC z b (n+1) x - M.lC z b' (n+1) x‖ ≤ 4 * π * M.g * ‖b - b'‖ * M.a (n+1) x := by
  have h := (M.table z).csol_sub_le (4 * π * M.g * b) (4 * π * M.g * b') (n+1, x)
  change _ ≤ _ * M.aΩ (n+1, x) at h
  rw [aΩ_succ, ← mul_sub, norm_mul] at h
  have e : ‖(4 * π * M.g : ℂ)‖ = 4 * π * M.g := by
    rw [show (4 * π * M.g : ℂ) = ((4 * π * M.g : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity) M.g_pos.le)]
  rw [e] at h
  unfold lC
  rw [add_sub_add_left_eq_sub]
  exact h

/-- **|δq_j| ≤ C'(1-q_j)|δb|** (07_thermal.tex:120-121) for all real b, small complex δb, all rows j ≥ 1 and all rapidities, with
constants that do not depend on b, on the row or on the rapidity. -/
theorem fill_increment (z : ℝ) : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (b : ℝ) (δ : ℂ), ‖δ‖ ≤ ε → ∀ j, 1 ≤ j → ∀ x,
    ‖M.qC z (b + δ) j x - M.q z b j x‖ ≤ C * (1 - M.q z b j x) * ‖δ‖ := by
  obtain ⟨N, hN⟩ := M.a_bdd
  have hN0 : 0 ≤ N := (M.a_pos 0 0).le.trans (hN 0 0)
  have hg : 0 < 4 * π * M.g := mul_pos (by positivity) M.g_pos
  have h1 : (1/2:ℝ) < π/2 := by linarith [Real.one_le_pi_div_two]
  have h0 : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨upC (1/2) * (4 * π * M.g * N), 1/2 / (4 * π * M.g * (N + 1)), by have := upC_pos h0 h1; positivity, by positivity,
    fun b δ hδ j hj x => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  set v := M.lC z (b + δ) (n+1) x - M.lC z b (n+1) x
  have h2 : ‖v‖ ≤ 4 * π * M.g * N * ‖δ‖ := by
    have h := M.norm_lC_sub_le z (b + δ) b n x
    rw [add_sub_cancel_left] at h
    refine h.trans ?_
    calc 4 * π * M.g * ‖δ‖ * M.a (n+1) x ≤ 4 * π * M.g * ‖δ‖ * N := mul_le_mul_of_nonneg_left (hN n x) (by positivity)
      _ = _ := by ring
  have h3 : ‖v‖ ≤ 1/2 := by
    refine h2.trans ?_
    have h4 : ‖δ‖ * (4 * π * M.g * (N + 1)) ≤ 1/2 := (le_div_iff₀ (by positivity)).1 hδ
    nlinarith [mul_nonneg hg.le (norm_nonneg δ)]
  have h5 := fill_increment_le h1 (M.l z b (n+1) x) h3
  have e : (M.l z b (n+1) x : ℂ) + v = M.lC z (b + δ) (n+1) x := by
    simp only [v, M.lC_ofReal]; ring
  rw [e] at h5
  refine h5.trans ?_
  have h6 : 0 ≤ upC (1/2) * (1 - M.q z b (n+1) x) :=
    mul_nonneg (upC_pos h0 h1).le (sub_nonneg.2 (M.q_lt_one z b (n+1) x).le)
  calc upC (1/2) * (1 - fill (M.l z b (n+1) x)) * ‖v‖ ≤ upC (1/2) * (1 - M.q z b (n+1) x) * (4 * π * M.g * N * ‖δ‖) :=
        mul_le_mul_of_nonneg_left h2 h6
    _ = _ := by ring

/-- **v = 4πg δb T + G K R(v)** (06_hyperbolic.tex:58-63) for the increment v = l(b+δ) - l(b) with real b and δ, where
R(v) = log(1+e^{l+v}) - h - q v.  All terms of the series are nonnegative. -/
theorem increment_eq (z b δ : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    HasSum (fun n => (KqOp μ M.S.s (M.q z b))^[n] (KOp μ M.S.s fun i y => M.h z (b + δ) i y - M.h z b i y -
        M.q z b i y * (M.l z (b + δ) i y - M.l z b i y)) j x)
      (M.l z (b + δ) j x - M.l z b j x - 4 * π * M.g * δ * M.T z b j x) := by
  set D := M.table z
  set Q := D.q (M.β b)
  have hQ : BM Q := D.q_bm _
  have hR := D.restR_bm (M.β b) (M.β (b + δ))
  have hq' : ∀ i, 1 ≤ i → ∀ y, Q (i, y) = M.q z b i y := fun i hi y => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact M.table_q z b m y
  have hsum := D.hasSum_increment (M.β b) (M.β (b + δ)) (j, x)
  have e1 : ∀ n, iter D.κ Q (fun ω => ∫ y, D.restR (M.β b) (M.β (b + δ)) y ∂D.κ ω) n (j, x) =
      (KqOp μ M.S.s (M.q z b))^[n] (KOp μ M.S.s fun i y => M.h z (b + δ) i y - M.h z b i y -
        M.q z b i y * (M.l z (b + δ) i y - M.l z b i y)) j x := by
    intro n
    rw [show iter D.κ Q (fun ω => ∫ y, D.restR (M.β b) (M.β (b + δ)) y ∂D.κ ω) n (j, x) = _ from
      iter_eq M.S hQ hR.kernel n hj x, KqOp_congr hq' n hj x]
    refine KqOp_iterate_congr (fun i hi y => ?_) n hj x
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [M.table_rows z hR.meas (fun n => HalfKernel.bm_row hR _)]
    refine KOp_congr (fun i hi y => ?_) hi y
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hl : D.l0 (m+1, y) = lref z (m+1) := lΩ_succ z m y
    unfold Table.restR Table.rincr
    rw [show D.q (M.β b) (m+1, y) = _ from hq' (m+1) (by omega) y, hl]
    unfold Model.h l
    ring
  have e2 : M.l z (b + δ) j x - M.l z b j x - 4 * π * M.g * δ * M.T z b j x =
      D.sol (M.β (b + δ)) (j, x) - D.sol (M.β b) (j, x) - (M.β (b + δ) - M.β b) * D.dens (M.β b) (j, x) := by
    unfold l T β; ring
  rw [e2]
  exact hsum.congr_fun fun n => (e1 n).symm

/-- **The perturbation G K δq** (07_thermal.tex:121-123): on bounded functions f its norm is at most C'|δb| sup|f|, for all real b
and small complex δb.  The series converges absolutely. -/
theorem perturbation_bound (z : ℝ) : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (b : ℝ) (δ : ℂ), ‖δ‖ ≤ ε → ∀ (f : ℕ → X → ℂ) (B : ℝ),
    (∀ i, 1 ≤ i → Measurable (f i)) → (∀ i, 1 ≤ i → ∀ x, ‖f i x‖ ≤ B) → ∀ j, 1 ≤ j → ∀ x,
      Summable (fun n => |(KqOp μ M.S.s (M.q z b))^[n]
        (KOp μ M.S.s fun i y => ‖(M.qC z (b + δ) i y - M.q z b i y) * f i y‖) j x|) ∧
      ∑' n, |(KqOp μ M.S.s (M.q z b))^[n]
        (KOp μ M.S.s fun i y => ‖(M.qC z (b + δ) i y - M.q z b i y) * f i y‖) j x| ≤ C * ‖δ‖ * B := by
  obtain ⟨C, ε, hC, hε, h⟩ := M.fill_increment z
  refine ⟨C, ε, hC, hε, fun b δ hδ f B hf hB j hj x => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl x)
  have h1q : ∀ i y, 0 < 1 - M.q z b i y := fun i y => sub_pos.2 (M.q_lt_one z b i y)
  have hlC : ∀ i, Measurable (M.lC z (b + δ) i) := fun i =>
    measurable_const.add (((M.table z).csol_cont _).measurable.comp measurable_prodMk_left)
  have hqC : ∀ i, Measurable (M.qC z (b + δ) i) := fun i =>
    (Complex.measurable_exp.comp (hlC i)).div ((Complex.measurable_exp.comp (hlC i)).const_add 1)
  have h2 := M.defect_bound z b (f := fun i y => ‖(M.qC z (b + δ) i y - M.q z b i y) * f i y‖ / (1 - M.q z b i y))
    (fun i hi => ((((hqC i).sub (Complex.measurable_ofReal.comp (M.q_cont z b i).measurable)).mul (hf i hi)).norm).div
      (measurable_const.sub (M.q_cont z b i).measurable)) (C := C * ‖δ‖ * B) (fun i hi y => ?_) hj x
  · have e : (fun i y => (1 - M.q z b i y) * (‖(M.qC z (b + δ) i y - M.q z b i y) * f i y‖ / (1 - M.q z b i y))) =
        fun i y => ‖(M.qC z (b + δ) i y - M.q z b i y) * f i y‖ := by
      funext i y
      rw [mul_div_cancel₀ _ (h1q i y).ne']
    rw [e] at h2
    exact h2
  · rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (h1q i y).le), div_le_iff₀ (h1q i y), norm_mul]
    calc ‖M.qC z (b + δ) i y - M.q z b i y‖ * ‖f i y‖ ≤ C * (1 - M.q z b i y) * ‖δ‖ * B :=
          mul_le_mul (h b δ hδ i hi y) (hB i hi y) (norm_nonneg _) (by have := (h1q i y).le; positivity)
      _ = _ := by ring

end Model

#print axioms one_add_exp_lower
#print axioms norm_fill_deriv_le
#print axioms rest_le
#print axioms fill_increment_le
#print axioms Model.lC_holomorphic
#print axioms Model.fill_increment
#print axioms Model.increment_eq
#print axioms Model.perturbation_bound
end XXZ.AnnalsGibbs.TBA
end
