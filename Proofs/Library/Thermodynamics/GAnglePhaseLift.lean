import XXZ.PhaseFourGAnglePhaseLimit

/-! Step 70, step70_assignment.md §2. Choose a single logarithm
along the real interval by integrating the logarithmic derivative.
This avoids independent choices of the additive integer at the centers. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles.Phase

variable {l M x σ n : ℝ} {f : ℂ → ℂ}

def realAxisLog (f : ℂ → ℂ) (l x : ℝ) :=
  Complex.log (f l) + ∫ t in l..x, logDeriv f (t:ℂ)

def realPhase (σ n l : ℝ) (f : ℂ → ℂ) (x : ℝ) :=
  σ*(realAxisLog f l x).im/(2*π*n)

def OnSegment (f : ℂ → ℂ) (l M : ℝ) :=
  ∀ x ∈ Icc l M, AnalyticAt ℂ f x ∧ f x ≠ 0

theorem OnSegment.lift_deriv (h : OnSegment f l M) (hx : x ∈ Icc l M) :
    HasDerivAt (realAxisLog f l) (logDeriv f x) x := by
  let F (t : ℝ) := logDeriv f (t:ℂ)
  let U := {t : ℝ | AnalyticAt ℂ f t ∧ f t ≠ 0}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht,hne⟩
    exact Complex.continuous_ofReal.continuousAt
      (ht.eventually_analyticAt.and (ht.continuousAt.eventually_ne hne))
  have hc : ContinuousOn F U := by
    rintro t ⟨ht,hne⟩
    exact ((ht.deriv.continuousAt.div ht.continuousAt hne).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hs : uIcc l x ⊆ Icc l M := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hi : IntervalIntegrable F volume l x := (hc.mono (hs.trans h)).intervalIntegrable
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter hu x (h x hx)) (hc.continuousAt (hu.mem_nhds (h x hx)))
  exact hd.const_add _

theorem OnSegment.exp_lift (h : OnSegment f l M) (hx : x ∈ Icc l M) :
    Complex.exp (realAxisLog f l x) = f x := by
  let F (t : ℝ) := f t * Complex.exp (-realAxisLog f l t)
  have hs : uIcc l x ⊆ Icc l M := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hd (t : ℝ) (ht : t ∈ uIcc l x) : HasDerivAt F (0:ℂ) t := by
    obtain ⟨ha,hne⟩ := h t (hs ht)
    have h' := ha.differentiableAt.hasDerivAt.comp_ofReal.mul (h.lift_deriv (hs ht)).neg.cexp
    have he : deriv f (t:ℂ)*Complex.exp (-realAxisLog f l t) +
        f t*(Complex.exp (-realAxisLog f l t)*(-logDeriv f t)) = 0 := by
      rw [logDeriv_apply]
      field_simp
      ring
    rw [← he]
    exact h'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _ => (0:ℂ)) hd
    intervalIntegrable_const
  have hn := (h l ⟨le_rfl,hx.1.trans hx.2⟩).2
  have hl : F l = 1 := by
    simp [F,realAxisLog,Complex.exp_neg,Complex.exp_log hn,hn]
  have hu : F x = F l := sub_eq_zero.mp (by simpa using he.symm)
  rw [hl] at hu
  change f x * Complex.exp (-realAxisLog f l x) = 1 at hu
  rw [Complex.exp_neg,← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _),one_mul] at hu
  exact hu.symm

theorem OnSegment.phase_deriv (h : OnSegment f l M) (hx : x ∈ Icc l M) (σ n : ℝ) :
    deriv (realPhase σ n l f) x = -(σ/π)*rate n x f := by
  have hi : HasDerivAt (fun t => (realAxisLog f l t).im) (logDeriv f x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (h.lift_deriv hx)
  unfold realPhase
  rw [((hi.const_mul σ).div_const _).deriv,rate]
  ring

theorem exp_negative {y : ℝ} {m : ℤ} (hs : σ = 1 ∨ σ = -1)
    (hy : σ*y = (m+(1:ℝ)/2)*(2*π)) :
    Complex.exp ((y:ℂ)*Complex.I) = -1 := by
  have h : ∃ k : ℤ, y = π+k*(2*π) := by
    rcases hs with rfl|rfl
    · exact ⟨m,by linarith⟩
    · refine ⟨-m-1,?_⟩
      push_cast
      linarith
  obtain ⟨k,rfl⟩ := h
  have he : ((π+k*(2*π):ℝ):ℂ)*Complex.I =
      π*Complex.I + k*(2*π*Complex.I) := by push_cast; ring
  rw [he,Complex.exp_periodic.int_mul k _,Complex.exp_pi_mul_I]

theorem OnSegment.numbered_negative (h : OnSegment f l M)
    (hx : x ∈ Icc l M) (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hN : Booking.Numbered (realPhase σ n l f) n x) :
    f x = -(‖f x‖:ℂ) := by
  obtain ⟨m,hm⟩ := hN
  let z := realAxisLog f l x
  have hy : σ*z.im = (m+(1:ℝ)/2)*(2*π) := by
    rw [← hm]
    change σ*z.im = n*(σ*z.im/(2*π*n))*(2*π)
    field_simp
  have he : Complex.exp z = f x := h.exp_lift hx
  rw [← he,Complex.norm_exp,Complex.ofReal_exp]
  calc
    _ = Complex.exp ((z.re:ℂ)+z.im*Complex.I) := by rw [Complex.re_add_im]
    _ = _ := by rw [Complex.exp_add,exp_negative hs hy,mul_neg_one]

theorem Limits.realPhase_deriv {α : ℝ} {t : Contour.Extension α} {F : ℕ → Factors}
    (h : Limits t F (Icc l M))
    (ha : ∀ᶠ n in atTop, ∀ x ∈ Icc l M, AnalyticAt ℂ (F n).psi x) :
    TendstoUniformlyOn (fun n : ℕ => deriv (realPhase t.σ n l (F n).psi))
      t.phaseDensity atTop (Icc l M) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ha,h.reg,Metric.tendstoUniformlyOn_iff.mp h.psi ε hε]
    with n hn hr hp x hx
  have hs : OnSegment (F n).psi l M := fun y hy => ⟨hn y hy,(hr y hy).psi_regular.ne⟩
  have he := hp x hx
  rw [Real.dist_eq] at he
  rw [Real.dist_eq,hs.phase_deriv hx]
  have heq : t.phaseDensity x - -(t.σ/π)*rate n x (F n).psi =
      -(t.σ/π)*(-t.σ*π*t.phaseDensity x - rate n x (F n).psi) := by
    rcases t.sign with hσ|hσ <;> rw [hσ] <;> field_simp
    ring
  have hb : |-(t.σ/π)| ≤ 1 := by
    rw [abs_neg,abs_div,abs_of_pos pi_pos,div_le_one pi_pos]
    rcases t.sign with hσ|hσ <;> rw [hσ] <;> norm_num <;> linarith [pi_gt_three]
  rw [heq,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans_lt he

end XXZ.Step70.Angles.Phase
end
