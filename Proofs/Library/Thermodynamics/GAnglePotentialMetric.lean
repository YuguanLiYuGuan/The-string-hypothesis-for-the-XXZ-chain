import XXZ.PhaseFourGAnglePotentialRatio
import XXZ.PhaseFourGAngleAssignmentTruncation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Step 70, step70_assignment.md §3. Normalize the hyperbolic
kernel before truncation. Its only singularity is the origin of
the cylinder. Quantitative comparison with the product metric
allows use of the common disc estimates. -/
noncomputable section
open Set Metric Real Filter
open scoped Topology
namespace XXZ.Step70.Angles.Potential
attribute [local instance] XXZ.Step70.Harmonic.period

def coordinates (p : Cylinder) : ℝ × ℝ := (exp (-|p.1|),‖p.2‖)
def distanceFactor (q : ℝ × ℝ) := √((1-q.1)^2+2*q.1*(1-cos q.2))
def amplitude (p : Cylinder) := distanceFactor (coordinates p)
def truncated (R : ℝ) (p : Cylinder) := -log (max (R/4) (amplitude p))

theorem norm_angle (p : Cylinder) : ‖p.2‖ ≤ π := by
  have he := AddCircle.norm_le_half_period (x:=p.2) (2*π) two_pi_pos.ne'
  rwa [abs_of_pos two_pi_pos,mul_div_cancel_left₀ _ two_ne_zero] at he

private theorem radial_bound (x : ℝ) : exp (-|x|) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))

private theorem radial_difference {x y : ℝ} (hx : y ≤ x) (hy : x ≤ 0) :
    exp x-exp y ≤ x-y := by
  have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel] at h1
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hx) (exp_le_one_iff.mpr hy)]

theorem coordinates_dist (p q : Cylinder) :
    dist (coordinates p) (coordinates q) ≤ dist p q := by
  have h1 : |exp (-|p.1|)-exp (-|q.1|)| ≤ |p.1-q.1| := by
    apply le_trans _ (abs_abs_sub_abs_le_abs_sub _ _)
    rcases le_total |p.1| |q.1| with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h))),
        abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [radial_difference (neg_le_neg h) (neg_nonpos.mpr (abs_nonneg _))]
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [radial_difference (neg_le_neg h) (neg_nonpos.mpr (abs_nonneg _))]
  simp only [coordinates,dist_eq_norm]
  exact max_le_max h1 (abs_norm_sub_norm_le _ _)

theorem amplitude_sq (p : Cylinder) :
    amplitude p ^ 2 = (1-exp (-|p.1|))^2+2*exp (-|p.1|)*(1-cos ‖p.2‖) := by
  unfold amplitude distanceFactor coordinates
  exact sq_sqrt (add_nonneg (sq_nonneg _)
    (mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))))

theorem amplitude_nonneg (p : Cylinder) : 0 ≤ amplitude p := sqrt_nonneg _

theorem amplitude_le (p : Cylinder) : amplitude p ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [amplitude_sq]
  have h := radial_bound p.1
  have hp := exp_pos (-|p.1|)
  nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos ‖p.2‖) hp.le]

private theorem lower_radial (p : Cylinder) :
    min 1 |p.1|/4 ≤ amplitude p := by
  have h0 : 1-exp (-|p.1|) ≤ amplitude p := by
    apply le_of_sq_le_sq _ (amplitude_nonneg _)
    rw [amplitude_sq]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr (cos_le_one _)))
  apply le_trans _ h0
  have ht := min_le_right (1:ℝ) |p.1|
  have hu := min_le_left (1:ℝ) |p.1|
  have hb := mul_le_mul_of_nonneg_right (add_one_le_exp |p.1|) (exp_pos (-|p.1|)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hb
  rcases le_total (exp (-|p.1|)) (1/4) with hh|hh
  · linarith
  linarith [mul_le_mul_of_nonneg_left hh (abs_nonneg p.1)]

private theorem lower_angle (p : Cylinder) :
    min 1 ‖p.2‖/4 ≤ amplitude p := by
  have h0 := norm_angle p
  have hu := min_le_left (1:ℝ) ‖p.2‖
  have hv := min_le_right (1:ℝ) ‖p.2‖
  rcases le_total (exp (-|p.1|)) (1/2) with hh|hh
  · have hs : 1-exp (-|p.1|) ≤ amplitude p := by
      apply le_of_sq_le_sq _ (amplitude_nonneg _)
      rw [amplitude_sq]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sub_nonneg.mpr (cos_le_one _)))
    linarith
  have h1 : ‖p.2‖/π ≤ sin (‖p.2‖/2) := by
    simpa using mul_le_sin (x:=‖p.2‖/2) (by positivity) (by linarith)
  have h2 : ‖p.2‖/4 ≤ ‖p.2‖/π :=
    div_le_div_of_nonneg_left (norm_nonneg _) pi_pos pi_lt_four.le
  have h3 : sin (‖p.2‖/2) ≤ amplitude p := by
    apply le_of_sq_le_sq _ (amplitude_nonneg _)
    have he := cos_two_mul_eq_one_sub (‖p.2‖/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at he
    rw [amplitude_sq,he]
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (sin (‖p.2‖/2))),
      sq_nonneg (1-exp (-|p.1|))]
  linarith

theorem amplitude_lower (p : Cylinder) : min 1 ‖p‖/4 ≤ amplitude p := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  rcases le_total |p.1| ‖p.2‖ with h|h
  · rw [max_eq_right h]
    exact lower_angle p
  rw [max_eq_left h]
  exact lower_radial p

theorem amplitude_pos {p : Cylinder} (h : p ≠ 0) : 0 < amplitude p :=
  (div_pos (lt_min one_pos (norm_pos_iff.mpr h)) (by norm_num)).trans_le (amplitude_lower _)

theorem remainder_eq {p : Cylinder} (hp : p ≠ 0) : remainder p = -log (amplitude p) := by
  have h1 : amplitude p ^ 2 = exp (-|p.1|)*(2*cosh p.1-2*cos ‖p.2‖) := by
    rw [amplitude_sq,← cosh_abs,cosh_eq]
    have h0 := exp_add (-|p.1|) |p.1|
    rw [neg_add_cancel,exp_zero] at h0
    linear_combination h0
  have h2 : 2*cosh p.1-2*cos ‖p.2‖ ≠ 0 := by
    intro he
    rw [he,mul_zero] at h1
    exact (pow_ne_zero 2 (amplitude_pos hp).ne') h1
  have h3 := congrArg log h1
  rw [log_pow,Nat.cast_ofNat,log_mul (exp_pos _).ne' h2,log_exp] at h3
  unfold remainder logRemainder cylinderLog
  linarith

theorem truncated_error {R : ℝ} (hr : 0 < R) (hR : R ≤ 1)
    {p : Cylinder} (hp : p ≠ 0) :
    0 ≤ remainder p-truncated R p ∧ remainder p-truncated R p ≤ logCut R ‖p‖ := by
  rw [remainder_eq hp,truncated,logCut]
  have hd := norm_pos_iff.mpr hp
  have hu := amplitude_pos hp
  rcases le_total (R/4) (amplitude p) with h|h
  · rw [max_eq_right h,sub_self]
    exact ⟨le_rfl,le_max_right _ _⟩
  rw [max_eq_left h,neg_sub_neg,← log_div (by positivity) hu.ne']
  have h1 : 1 ≤ R/4/amplitude p := (le_div_iff₀ hu).mpr (by rwa [one_mul])
  refine ⟨log_nonneg h1,?_⟩
  rcases le_total ‖p‖ 1 with he|he
  · have h2 := amplitude_lower p
    rw [min_eq_right he] at h2
    have h3 : R/4/amplitude p ≤ R/‖p‖ := by
      rw [div_le_div_iff₀ hu hd]
      nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]
    exact (log_le_log (by positivity) h3).trans (le_max_left _ _)
  have h2 := amplitude_lower p
  rw [min_eq_left he] at h2
  exact (log_nonpos (by positivity) ((div_le_one hu).mpr (by linarith))).trans (le_max_right _ _)

theorem truncated_uniform {R : ℝ} (hr : 0 < R) : UniformContinuous (truncated R) := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) π
  let G (q : ℝ × ℝ) := -log (max (R/4) (distanceFactor q))
  have hc : Continuous G := by
    have h0 : Continuous (fun q : ℝ × ℝ => max (R/4) (distanceFactor q)) := by
      unfold distanceFactor
      fun_prop
    exact (h0.log (fun q => (lt_of_lt_of_le (by positivity : 0 < R/4) (le_max_left _ _)).ne')).neg
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hm (p : Cylinder) : coordinates p ∈ K :=
    ⟨⟨(exp_pos _).le,radial_bound _⟩,norm_nonneg _,norm_angle p⟩
  have hu := hK.uniformContinuousOn_of_continuous hc.continuousOn
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  exact ⟨δ,hδ,fun p q hpq => hd _ (hm p) _ (hm q) ((coordinates_dist p q).trans_lt hpq)⟩

end XXZ.Step70.Angles.Potential
end
