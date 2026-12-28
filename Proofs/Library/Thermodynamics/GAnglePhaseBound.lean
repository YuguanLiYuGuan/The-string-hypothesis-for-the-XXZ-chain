import XXZ.PhaseFourGAnglePhaseLimit

/-! Step 70, step70_assignment.md §§2,6. The positive derivative of
the limiting phase gives a linear lower bound for the modulus of
the logarithmic derivative. Transfer it to the negative reciprocal
after removal of the two linear factors in (8), allowing a bounded
term for self-interaction. -/
noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Angles.Phase
open Contour.Extension Assignment

variable {α l M x : ℝ} {j : ℕ} {F : ℕ → Factors}

theorem Limits.logDeriv_lower (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc l M,
      c*n < ‖logDeriv (F n).psi x‖ := by
  let t := atRow hα hi j
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl)
    t.phaseDensity_continuous.continuousOn
  have hp (x : ℝ) : 0 < t.phaseDensity x := phaseDensity_pos hα hi j x
  have hc := mul_pos pi_pos (hp a)
  refine ⟨_,hc,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    Metric.tendstoUniformlyOn_iff.mp h.psi _ (half_pos hc)] with n hn hh x hx
  have h1 := hh x hx
  rw [Real.dist_eq] at h1
  have h2 : |-(t.σ)*π*t.phaseDensity x| = π*t.phaseDensity x := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos pi_pos,abs_of_pos (hp x)]
    rcases t.sign with hs|hs <;> simp [hs]
  have h3 := abs_sub_abs_le_abs_sub (-(t.σ)*π*t.phaseDensity x) (rate n x (F n).psi)
  change |-(t.σ)*π*t.phaseDensity x - rate n x (F n).psi| < _ at h1
  rw [h2] at h3
  have h4 : π*t.phaseDensity a/2 < |rate n x (F n).psi| := by
    linarith [mul_le_mul_of_nonneg_left (show t.phaseDensity a ≤ t.phaseDensity x from ha hx) pi_pos.le]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [rate,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*(n:ℝ)),lt_div_iff₀
    (by positivity : 0 < 2*(n:ℝ))] at h4
  refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
  linarith

structure CircleComparison (n : ℕ) (x : ℝ) (f g : ℂ → ℂ) (a b : ℂ) : Prop where
  left : ‖a-x‖ ≤ assignmentError n
  right : ‖b-x‖ ≤ assignmentError n
  regular : Regular g x
  analytic : DiffContOnCl ℂ (f/g) (ball (x:ℂ) (1/(n:ℝ)^5))
  boundary : ∀ z ∈ sphere (x:ℂ) (1/(n:ℝ)^5), ∃ A : ℂ,
    ‖A-1‖ ≤ assignmentError n/(1/(n:ℝ)^5) ∧ (f/g) z = A*((z-a)/(z-b))

theorem CircleComparison.error {n : ℕ} {f g : ℂ → ℂ} {a b : ℂ} (h : CircleComparison n x f g a b)
    (hf : Regular f x) (hn : 0 < n) (he : 12*assignmentError n ≤ 1/(n:ℝ)^5) :
    ‖logDeriv f x + logDeriv (fun z => (-1:ℂ) / g z) x‖ ≤
      12*assignmentError n / (1/(n:ℝ)^5)^2 := by
  rw [negative_reciprocal h.regular.ne h.regular.diff,← sub_eq_add_neg]
  exact derivative_after_cancellation (by positivity) he h.left h.right h.analytic h.boundary
    hf.ne h.regular.ne hf.diff h.regular.diff

theorem Limits.smooth_lower (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc l M, ∀ g a b,
      CircleComparison n x (F n).psi g a b → ∀ L : ℂ,
      ‖L - logDeriv (fun z => (-1:ℂ) / g z) x‖ ≤ B → c*n < ‖L‖ := by
  obtain ⟨c,hc,hlow⟩ := h.logDeriv_lower hα hi hl
  have hδ : ∀ᶠ n : ℕ in atTop, 12*assignmentError n / (1/(n:ℝ)^5)^2 < 1 := by
    simpa only [pow_zero,one_mul] using (derivative_error_limit 0).eventually_lt_const zero_lt_one
  have hh : Tendsto (fun n : ℕ => c/2*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc)
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hlow,h.reg,radius_comparison,eventually_gt_atTop 0,hδ,
    hh.eventually (eventually_gt_atTop (B+1))] with n hn hr he hpos hd hb x hx g a b hg L hL
  have hu := (hg.error (hr x hx).psi_regular hpos he).trans_lt hd
  let D := logDeriv (fun z => (-1:ℂ) / g z) x
  have h2 := norm_sub_norm_le D L
  rw [norm_sub_rev] at h2
  have h3 := norm_sub_norm_le (logDeriv (F n).psi x) (-D)
  rw [norm_neg,sub_neg_eq_add] at h3
  unfold D at h2 h3
  linarith [hn x hx]

end XXZ.Step70.Angles.Phase
end
