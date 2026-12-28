import XXZ.PhaseFourGAngleAssignmentRegions

/-! Step 70, step70_assignment.md §6, equation (8). On the circle
of radius n⁻⁵ the ratio of the two deleted linear factors is close
to one. The maximum principle and Cauchy's first derivative estimate
transfer the comparison of the analytic factors to the center. -/
noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Angles.Assignment

variable {a b c z : ℂ} {E R ε : ℝ} {f g : ℂ → ℂ}

theorem linear_ratio (hR : 0 < R) (he : 2*E ≤ R)
    (ha : ‖a-c‖ ≤ E) (hb : ‖b-c‖ ≤ E) (hz : z ∈ sphere c R) :
    ‖(z-a)/(z-b)-1‖ ≤ 4*E/R := by
  rw [mem_sphere_iff_norm] at hz
  have h1 := dist_triangle z b c
  have h2 := dist_triangle b c a
  simp only [dist_eq_norm] at h1 h2
  rw [norm_sub_rev c a] at h2
  have hp : 0 < ‖z-b‖ := by linarith
  have h3 : (z-a)/(z-b)-1 = (b-a)/(z-b) := by
    field_simp [norm_pos_iff.mp hp]
    ring
  rw [h3,norm_div,div_le_div_iff₀ hp hR]
  have he' : 0 ≤ E := (norm_nonneg _).trans ha
  nlinarith [mul_le_mul_of_nonneg_right (show ‖b-a‖ ≤ 2*E by linarith) hR.le,
    mul_le_mul_of_nonneg_left (show R ≤ 2*‖z-b‖ by linarith) he']

theorem logDeriv_boundary (hR : 0 < R) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hd : DiffContOnCl ℂ (f/g) (ball c R))
    (hb : ∀ z ∈ sphere c R, ‖(f/g) z - 1‖ ≤ ε)
    (hf : f c ≠ 0) (hg : g c ≠ 0)
    (hdf : DifferentiableAt ℂ f c) (hdg : DifferentiableAt ℂ g c) :
    ‖logDeriv f c - logDeriv g c‖ ≤ 2*ε/R := by
  have hu : DiffContOnCl ℂ (fun z => (f/g) z-1) (ball c R) :=
    hd.sub diffContOnCl_const
  have h1 : ‖(f/g) c - 1‖ ≤ ε :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hu
      (fun w hw => hb w (frontier_ball_subset_sphere hw)) (subset_closure (mem_ball_self hR))
  have h2 := norm_sub_norm_le (1:ℂ) ((f/g) c)
  rw [norm_one,norm_sub_rev] at h2
  have hp : 0 < ‖(f/g) c‖ := by linarith
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hu hb
  rw [deriv_sub_const] at h3
  rw [← logDeriv_div c hf hg hdf hdg,logDeriv_apply,norm_div,div_le_iff₀ hp]
  have h4 := mul_le_mul_of_nonneg_left (show 1 ≤ 2*‖(f/g) c‖ by linarith)
    (div_nonneg he hR.le)
  rw [mul_one] at h4
  exact (h3.trans h4).trans_eq (by ring)

theorem negative_reciprocal (hf : f c ≠ 0) (hdf : DifferentiableAt ℂ f c) :
    logDeriv (fun z => (-1:ℂ) / f z) c = -logDeriv f c := by
  rw [logDeriv_fun_div c (f:=fun _ => (-1:ℂ)) (by norm_num) hf
    (differentiableAt_const _) hdf,logDeriv_const,Pi.zero_apply,zero_sub]

theorem derivative_after_cancellation (hR : 0 < R) (he : 12*E ≤ R)
    (ha : ‖a-c‖ ≤ E) (hb : ‖b-c‖ ≤ E)
    (hd : DiffContOnCl ℂ (f/g) (ball c R))
    (hcircle : ∀ z ∈ sphere c R, ∃ A : ℂ, ‖A-1‖ ≤ E/R ∧
      (f/g) z = A * ((z-a)/(z-b)))
    (hf : f c ≠ 0) (hg : g c ≠ 0)
    (hdf : DifferentiableAt ℂ f c) (hdg : DifferentiableAt ℂ g c) :
    ‖logDeriv f c - logDeriv g c‖ ≤ 12*E/R^2 := by
  have he' : 0 ≤ E := (norm_nonneg _).trans ha
  have hbound (z : ℂ) (hz : z ∈ sphere c R) : ‖(f/g) z - 1‖ ≤ 6*E/R := by
    obtain ⟨A,hA,hz'⟩ := hcircle z hz
    have h1 := linear_ratio hR (by linarith) ha hb hz
    have h2 : ‖(z-a)/(z-b)‖ ≤ 2 := by
      have h3 := norm_sub_norm_le ((z-a)/(z-b)) 1
      rw [norm_one] at h3
      have hu : 4*E/R ≤ 1 := (div_le_one hR).mpr (by linarith)
      linarith
    have h4 := mul_le_mul hA h2 (norm_nonneg _) (div_nonneg he' hR.le)
    rw [hz',show A*((z-a)/(z-b))-1 =
      (A-1)*((z-a)/(z-b)) + ((z-a)/(z-b)-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add h4 h1).trans_eq (by ring)
  have hu := logDeriv_boundary hR (by positivity : 0 ≤ 6*E/R)
    ((div_le_iff₀ hR).mpr (by linarith)) hd hbound hf hg hdf hdg
  exact hu.trans_eq (by field_simp; ring)

def assignmentError (n : ℝ) := exp (-(log n)^2/2)

theorem assignmentError_sq (n : ℝ) : assignmentError n ^ 2 = minRadius n := by
  rw [assignmentError,minRadius,sq,← exp_add]
  congr 1
  ring

theorem assignmentError_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * assignmentError n) atTop (𝓝 0) := by
  have ht := (minRadius_power_limit (k*2)).sqrt
  rw [sqrt_zero] at ht
  refine ht.congr fun n => ?_
  rw [pow_mul,← assignmentError_sq,← mul_pow,sqrt_sq (by unfold assignmentError; positivity)]

theorem radius_comparison :
    ∀ᶠ n : ℕ in atTop, 12*assignmentError n ≤ 1/(n:ℝ)^5 := by
  have h : Tendsto (fun n : ℕ => 12*((n:ℝ)^5*assignmentError n)) atTop (𝓝 0) := by
    simpa using (assignmentError_limit 5).const_mul 12
  filter_upwards [h.eventually_lt_const zero_lt_one,eventually_gt_atTop 0] with n hn hpos
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^5)]
  linarith

theorem derivative_error_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * (12*assignmentError n / (1/(n:ℝ)^5)^2))
      atTop (𝓝 0) := by
  have h := (assignmentError_limit (k+10)).const_mul 12
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [pow_add,div_pow,one_pow,one_div,div_inv_eq_mul]
  ring

end XXZ.Step70.Angles.Assignment
