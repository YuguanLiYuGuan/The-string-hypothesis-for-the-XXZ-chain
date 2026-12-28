import XXZ.PhaseFourSiteNodeGap

/-! Half-disc argument for Appendix A.1. The auxiliary exponential and
the maximum principle below follow PhaseFourSiteNodeGap.half_bound.
The boundary hypothesis is now imposed only away from the diameter.
This lets a polynomial factor cancel the loss as Re η approaches zero. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology ComplexConjugate
namespace XXZ.Paper93B.HS
variable {α z : ℂ} {R B C : ℝ} {f : ℂ → ℂ}

private def test (R s : ℝ) (u : ℂ) : ℂ := (2*R*s)*u-u^2

private lemma test_re (s : ℝ) (u : ℂ) :
    (test R s u).re = ‖u‖^2 + 2*u.re*(R*s-u.re) := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [test,sub_re,pow_two,mul_re,mul_im,ofReal_re,ofReal_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im=0 by norm_num]
  ring

private lemma test_upper {s : ℝ} (hs : |s| = 1) {u : ℂ} (hu : ‖u‖ ≤ R) (hr : R ≤ 1) :
    (test R s u).re ≤ 3*‖u‖ := by
  have hr₀ := (norm_nonneg u).trans hu
  refine (re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  simp only [norm_mul,norm_ofNat,norm_real,Real.norm_eq_abs,hs,abs_of_nonneg hr₀,norm_pow]
  nlinarith [norm_nonneg u]

theorem half_bound (ha : α.re = 0) (hr : R ≤ 1) (hb : 0 ≤ B)
    (hd : ∀ z, ‖z-α‖ ≤ R → DifferentiableAt ℂ f z)
    (hi : ∀ z, ‖z-α‖ ≤ R → z.re = 0 → ‖f z‖ ≤ Real.exp C)
    (hc : ∀ z, ‖z-α‖ = R → z.re ≠ 0 → ‖f z‖ ≤ Real.exp (C+B*R^2))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hx : 0 < s*z.re) (hz : ‖z-α‖ < R) :
    ‖f z‖ ≤ Real.exp (C+3*B*‖z-α‖) := by
  let g (u : ℂ) : ℂ := f u * exp (-B * test R s (u-α))
  have he (u : ℂ) : ‖g u‖ = ‖f u‖ * Real.exp (-(B * (test R s (u-α)).re)) := by
    simp [g,norm_exp,mul_re]
  let U : Set ℂ := ball α R ∩ {w : ℂ | 0 < s*w.re}
  have ho : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hcl : closure U ⊆ closedBall α R ∩ {w : ℂ | 0 ≤ s*w.re} := by
    refine closure_minimal (fun w hw => ⟨ball_subset_closedBall hw.1,(show 0 < s*w.re from hw.2).le⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop)))
  have hg : DiffContOnCl ℂ g U := by
    have hh : DifferentiableOn ℂ g (closure U) := by
      intro w hw
      have hh := hd w (by simpa only [mem_closedBall,dist_eq_norm] using (hcl hw).1)
      apply DifferentiableAt.differentiableWithinAt
      unfold g test
      fun_prop
    exact ⟨hh.mono subset_closure,hh.continuousOn⟩
  have hu : ∀ w ∈ frontier U, ‖g w‖ ≤ Real.exp C := by
    intro w hw
    obtain ⟨hw₁,hw₂⟩ := hcl hw.1
    rw [mem_closedBall,dist_eq_norm] at hw₁
    change 0 ≤ s*w.re at hw₂
    have hf : ‖f w‖ ≤ Real.exp (C+B*(test R s (w-α)).re) := by
      rw [test_re,sub_re,ha,sub_zero]
      rcases eq_or_lt_of_le hw₂ with h|h
      · have hw₀ : w.re = 0 := (mul_eq_zero.mp h.symm).resolve_left (by rcases hs with rfl|rfl <;> norm_num)
        apply (hi w hw₁ hw₀).trans
        rw [Real.exp_le_exp,hw₀]
        simp only [mul_zero,zero_mul,add_zero]
        exact le_add_of_nonneg_right (by positivity)
      have hwR : ‖w-α‖ = R := hw₁.eq_or_lt.resolve_right fun hl => hw.2
        (by rw [ho.interior_eq]; exact ⟨by simpa only [mem_ball,dist_eq_norm] using hl,h⟩)
      apply (hc w hwR (right_ne_zero_of_mul h.ne')).trans
      rw [Real.exp_le_exp,hwR]
      refine add_le_add_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hb) _
      have hp := (abs_re_le_norm (w-α)).trans hw₁
      rw [sub_re,ha,sub_zero,abs_le] at hp
      rcases hs with rfl|rfl
      · simp at h
        exact mul_nonneg (by positivity) (by linarith)
      · simp at h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    rw [he]
    exact (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add]; ring_nf)
  have hh := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
    hg hu (subset_closure (show z ∈ U from ⟨by simpa only [mem_ball,dist_eq_norm] using hz,hx⟩))
  rw [he,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),←Real.exp_add] at hh
  apply hh.trans
  rw [Real.exp_le_exp]
  have ht := test_upper (show |s|=1 by rcases hs with rfl|rfl <;> norm_num) hz.le hr
  linarith [mul_le_mul_of_nonneg_left ht hb]

/-- The polynomial vanishes at the two endpoints of the diameter. -/
def weight (u : ℂ) := (2*u)^2+1

theorem weight_circle {u : ℂ} (h : ‖u‖ = 1/2) :
    ‖weight u‖ = 4*|u.re| := by
  let v := 2*u
  have hv : ‖v‖=1 := by rw [show v=2*u from rfl,norm_mul,norm_ofNat,h]; norm_num
  have he : weight u = v * (v + conj v) := by
    change v^2+1 = _
    rw [mul_add,Complex.mul_conj',hv,sq]
    norm_num
  rw [he,add_conj,norm_mul,hv,one_mul,norm_real,Real.norm_eq_abs,
    show v.re = 2*u.re by simp [v],abs_mul,abs_mul]
  norm_num
  ring

theorem weight_ball {u : ℂ} (h : ‖u‖ ≤ 1/2) : ‖weight u‖ ≤ 2 := by
  have hv : ‖2*u‖ ≤ 1 := by rw [norm_mul,norm_ofNat]; linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,norm_one]
  linarith [pow_le_one₀ (norm_nonneg _) hv (n:=2)]

theorem weight_real (x : ℝ) : 1 ≤ ‖weight x‖ := by
  apply le_trans _ (re_le_norm _)
  simp only [weight,add_re,one_re,sq,mul_re,mul_im,ofReal_re,ofReal_im]
  norm_num
  nlinarith [sq_nonneg x]

theorem two_sides (ha : α.re = 0) (hr : R ≤ 1) (hb : 0 ≤ B)
    (hd : ∀ z, ‖z-α‖ ≤ R → DifferentiableAt ℂ f z)
    (hi : ∀ z, ‖z-α‖ ≤ R → z.re = 0 → ‖f z‖ ≤ Real.exp C)
    (hc : ∀ z, ‖z-α‖ = R → z.re ≠ 0 → ‖f z‖ ≤ Real.exp (C+B*R^2))
    (hz : ‖z-α‖ < R) : ‖f z‖ ≤ Real.exp (C+3*B*‖z-α‖) := by
  rcases lt_trichotomy z.re 0 with h|h|h
  · exact half_bound ha hr hb hd hi hc (Or.inr rfl) (by linarith) hz
  · exact (hi z hz.le h).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  exact half_bound ha hr hb hd hi hc (Or.inl rfl) (by linarith) hz

end XXZ.Paper93B.HS
end
