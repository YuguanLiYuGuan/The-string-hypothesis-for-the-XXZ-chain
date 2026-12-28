import XXZ.PhaseFourGAnglePhaseBoundary

/-! Step 70, step70_assignment.md §2. Restrict a local logarithm
to the real axis, then project a zero onto a half-integer level of
the real phase. The lower Lipschitz bound controls its distance
to this real center by the fusion inversion error. -/
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles.Phase

variable {a x R r c C b σ n l M : ℝ} {f L p : ℂ → ℂ} {z : ℂ}

theorem exponential_negative (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hz : exponential σ n p z = -1) :
    (p z).im = 0 ∧ ∃ k : ℤ, n*(p z).re = k+(1:ℝ)/2 := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (hz.trans Complex.exp_pi_mul_I.symm)
  have hπ : (2:ℂ)*π*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero
  have heq : (σ:ℂ)*n*p z = m+(1:ℂ)/2 := by
    apply mul_right_cancel₀ hπ
    linear_combination hm
  have hσ : σ ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  rw [show (m:ℂ)+1/2 = ((m+(1:ℝ)/2:ℝ):ℂ) by norm_num] at heq
  have him := congrArg Complex.im heq
  have hre := congrArg Complex.re heq
  simp [Complex.mul_re,Complex.mul_im] at him hre
  refine ⟨him.resolve_left (not_or.mpr ⟨hσ,hn.ne'⟩),?_⟩
  rcases hs with rfl|rfl
  · exact ⟨m,by linarith⟩
  · refine ⟨-m-1,?_⟩
    push_cast
    linarith

private theorem dist_cast (x a : ℝ) : dist (x:ℂ) (a:ℂ) = dist x a := by
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,dist_eq_norm]

theorem OnSegment.local_log (h : OnSegment f l M)
    (ha : a ∈ Icc l M) (hx : x ∈ Icc l M) (hxr : dist x a < r)
    (hL : L a = realAxisLog f l a)
    (hd : ∀ z ∈ ball (a:ℂ) r, HasDerivAt L (logDeriv f z) z) :
    L x = realAxisLog f l x := by
  let F (t : ℝ) := L t - realAxisLog f l t
  have h0 (t : ℝ) (ht : t ∈ uIcc a x) : HasDerivAt F (0:ℂ) t := by
    have ht' : (t:ℂ) ∈ ball (a:ℂ) r := by
      rw [mem_ball,dist_cast,dist_comm]
      exact (dist_left_le_of_mem_uIcc ht).trans_lt (by rwa [dist_comm])
    have hd' := (hd t ht').comp_ofReal.sub (h.lift_deriv (uIcc_subset_Icc ha hx ht))
    rw [sub_self] at hd'
    exact hd'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _ => (0:ℂ)) h0
    intervalIntegrable_const
  have hf : F x = F a := sub_eq_zero.mp (by simpa using he.symm)
  simpa only [F,hL,sub_self,sub_eq_zero] using hf

private theorem mem_center {x : ℝ} (hx : x ∈ Icc (a-R) (a+R)) :
    (x:ℂ) ∈ closedBall (a:ℂ) R := by
  rw [mem_closedBall,dist_cast,Real.dist_eq,abs_le]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem Disc.project (h : Disc p (a:ℂ) R c C)
    (hz : z ∈ closedBall (a:ℂ) R) (hd : C*dist z (a:ℂ) ≤ c*R) :
    ∃ x ∈ Icc (a-R) (a+R), (p x).re = (p z).re := by
  let g (x : ℝ) := (p x).re
  let J := Icc (a-R) (a+R)
  have h0 (x : ℝ) (hx : x ∈ J) : HasDerivAt g (deriv p x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (h.diff x (mem_center hx)).hasDerivAt.comp_ofReal
  have h1 : DifferentiableOn ℝ g J := fun x hx => (h0 x hx).differentiableAt.differentiableWithinAt
  have h2 : ∀ x ∈ interior J, c ≤ deriv g x := by
    intro x hx
    have he := interior_subset hx
    rw [(h0 x he).deriv]
    exact h.re x (mem_center he)
  have hh := (convex_Icc (a-R) (a+R)).mul_sub_le_image_sub_of_le_deriv h1.continuousOn
    (h1.mono interior_subset) h2
  have hr := h.radius
  have ha : a ∈ J := ⟨by linarith,by linarith⟩
  have hb : a-R ≤ a+R := by linarith
  have h3 := hh _ (left_mem_Icc.mpr hb) _ ha ha.1
  have h4 := hh _ ha _ (right_mem_Icc.mpr hb) ha.2
  have h5 : |(p z).re - g a| ≤ c*R := by
    rw [show (p z).re - g a = (p z-p a).re by rw [Complex.sub_re]]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← dist_eq_norm]
    exact (h.upper_dist hz h.center).trans hd
  rw [abs_le] at h5
  exact intermediate_value_Icc hb h1.continuousOn ⟨by linarith,by linarith⟩

theorem Disc.project_distance (h : Disc p (a:ℂ) R c C)
    (hz : z ∈ closedBall (a:ℂ) R) (hx : x ∈ Icc (a-R) (a+R))
    (hre : (p x).re = (p z).re) (him : (p z).im = 0)
    (hsmall : |(p x).im| ≤ c/2*b) : dist z (x:ℂ) ≤ b := by
  have h0 := h.lower_dist (mem_center hx) hz
  have he : p x-p z = ((p x).im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [hre,him]
  rw [dist_eq_norm (p x),he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,dist_comm] at h0
  exact le_of_mul_le_mul_left (h0.trans hsmall) (half_pos h.lower)


/-- Uniform estimates for Ψ at a single chain length, after reducing
the radius so that the real part of the scaled derivative is positive. -/
structure Band (f : ℂ → ℂ) (σ n l M r c C : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  size : 0 < n
  lower : 0 < c
  upper : 0 < C
  radius : Assignment.assignmentError n < r
  diameter : n*C*(2*Assignment.assignmentError n) < 1
  error : fusionError n ≤ Assignment.assignmentError n
  modulus : ∀ a ∈ Icc l M, |log ‖f a‖| ≤ π*n*c*fusionError n
  regular : ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r, AnalyticAt ℂ f z ∧ f z ≠ 0 ∧
    c ≤ (scale σ n (logDeriv f z)).re ∧ ‖scale σ n (logDeriv f z)‖ ≤ C

namespace Band
open Assignment

theorem pos (h : Band f σ n l M r c C) : 0 < r :=
  (show 0 < assignmentError n from exp_pos _).trans h.radius

theorem segment (h : Band f σ n l M r c C) : OnSegment f l M := by
  intro u hu
  obtain ⟨h1,h2,_⟩ := h.regular u hu _ (mem_ball_self h.pos)
  exact ⟨h1,h2⟩

theorem interval (h : Band f σ n l M r c C) :
    Booking.OnInterval (realPhase σ n l f) l M C := by
  intro u hu
  obtain ⟨_,_,h1,h2⟩ := h.regular u hu _ (mem_ball_self h.pos)
  rw [h.segment.phase_deriv hu,rate,
    show -(σ/π)*(-(logDeriv f u).im/(2*n)) = (scale σ n (logDeriv f u)).re by
      rw [scale_re]; ring]
  exact ⟨h.lower.trans_le h1,(Complex.re_le_norm _).trans h2⟩

/-- An interior root of 1+Ψ is close to a real half-integer level. -/
theorem project_zero (h : Band f σ n l M r c C)
    (hR : 0 < R) (hRr : R < r) (hI : Icc (a-R) (a+R) ⊆ Icc l M)
    (hz : z ∈ closedBall (a:ℂ) R) (hd : C*dist z (a:ℂ) ≤ c*R)
    (he : 1+f z = 0) :
    ∃ x ∈ Icc l M, Booking.Numbered (realPhase σ n l f) n x ∧
      dist z (x:ℂ) ≤ fusionError n := by
  have ha := hI (show a ∈ Icc (a-R) (a+R) from ⟨by linarith,by linarith⟩)
  have ha' := h.regular a ha
  obtain ⟨L,hL,hD⟩ := log_on_ball h.pos (fun z hz => ⟨(ha' z hz).1,(ha' z hz).2.1⟩)
    (h.segment.exp_lift ha)
  let p := fun z => scale σ n (L z)
  have h₁ (w : ℂ) (hw : w ∈ closedBall (a:ℂ) R) :
      HasDerivAt p (scale σ n (logDeriv f w)) w :=
    scale_deriv (hD w (closedBall_subset_ball hRr hw)).1 σ n
  have h₂ : Disc p (a:ℂ) R c C := by
    refine ⟨hR,h.lower,fun w hw => (h₁ w hw).differentiableAt,?_,?_⟩
    · intro w hw
      rw [(h₁ w hw).deriv]
      exact (ha' w (closedBall_subset_ball hRr hw)).2.2.1
    · intro w hw
      rw [(h₁ w hw).deriv]
      exact (ha' w (closedBall_subset_ball hRr hw)).2.2.2
  have he' : exponential σ n p z = -1 := by
    rw [exponential,show p z = scale σ n (L z) from rfl,
      scale_exp h.sign h.size,(hD z (closedBall_subset_ball hRr hz)).2]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm,he])
  obtain ⟨hi,k,hk⟩ := exponential_negative h.sign h.size he'
  obtain ⟨x,hx,hre⟩ := h₂.project hz hd
  have hx' := hI hx
  have hdist : dist x a < r := by
    rw [← dist_cast]
    exact (mem_closedBall.mp (mem_center hx)).trans_lt hRr
  have hlog := h.segment.local_log ha hx' hdist hL (fun w hw => (hD w hw).1)
  refine ⟨x,hx',⟨k,?_⟩,h₂.project_distance hz hx hre hi ?_⟩
  · rw [← hk,← hre]
    unfold p
    rw [hlog,scale_re]
    rfl
  have hn := h.size
  have hm := h.modulus x hx'
  rw [← h.segment.exp_lift hx',Complex.norm_exp,log_exp] at hm
  unfold p
  rw [hlog,scale_im,abs_div,abs_neg,abs_mul,
    show |σ| = 1 by rcases h.sign with hσ|hσ <;> rw [hσ] <;> norm_num,
    one_mul,abs_of_pos (by positivity : 0 < 2*π*n),div_le_iff₀ (by positivity : 0 < 2*π*n)]
  exact hm.trans_eq (by ring)

theorem center_unique (h : Band f σ n l M r c C)
    (ha : a ∈ Icc l M) (hx : x ∈ Icc l M)
    (hA : Booking.Numbered (realPhase σ n l f) n a)
    (hX : Booking.Numbered (realPhase σ n l f) n x)
    (hza : dist z (a:ℂ) ≤ assignmentError n)
    (hzx : dist z (x:ℂ) ≤ assignmentError n) : a = x := by
  have hdist : |x-a| ≤ 2*assignmentError n := by
    rw [← Real.dist_eq,← dist_cast]
    linarith [dist_triangle (x:ℂ) z (a:ℂ),dist_comm z (x:ℂ)]
  obtain ⟨_,d,_,_,_,hne,hD⟩ := h.interval.increment h.size ha hx hA hX
    (mul_le_mul_of_nonneg_left hdist h.size.le)
  have hd : |d| < (1:ℤ) := by
    have hh : |(d:ℝ)| < 1 := hD.trans_lt (by linarith [h.diameter])
    exact_mod_cast hh
  by_contra he
  have := hne he
  rw [abs_lt] at hd
  omega

theorem zero_near_center (h : Band f σ n l M r c C)
    (ha : a ∈ Icc l M) (hA : Booking.Numbered (realPhase σ n l f) n a) :
    ∃ z : ℂ, dist z (a:ℂ) ≤ fusionError n ∧ 1+f z = 0 ∧
      deriv (fun w => 1+f w) z ≠ 0 ∧
      ∀ w : ℂ, dist w (a:ℂ) ≤ assignmentError n → 1+f w = 0 → w = z := by
  have hd (z : ℂ) (hz : z ∈ ball (a:ℂ) r) : AnalyticAt ℂ f z ∧ f z ≠ 0 :=
    ⟨(h.regular a ha z hz).1,(h.regular a ha z hz).2.1⟩
  have hl {b : ℝ} (hb : b < r) (z : ℂ) (hz : z ∈ closedBall (a:ℂ) b) :=
    (h.regular a ha z (closedBall_subset_ball hb hz)).2.2.1
  have hu {b : ℝ} (hb : b < r) (z : ℂ) (hz : z ∈ closedBall (a:ℂ) b) :=
    (h.regular a ha z (closedBall_subset_ball hb hz)).2.2.2
  have hsmall := h.error.trans_lt h.radius
  have hs : n*C*(2*fusionError n) < 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.error zero_le_two)
      (mul_pos h.size h.upper).le).trans_lt h.diameter
  obtain ⟨z,hz,he,hD,_⟩ := numbered_simple_zero h.sign h.size (exp_pos _) hsmall h.lower hs ha
    h.segment hd (hl hsmall) (hu hsmall) (h.modulus a ha) hA
  have hm := (h.modulus a ha).trans
    (mul_le_mul_of_nonneg_left h.error (mul_pos (mul_pos pi_pos h.size) h.lower).le)
  obtain ⟨_,_,_,_,hun⟩ := numbered_simple_zero h.sign h.size (exp_pos _) h.radius h.lower
    h.diameter ha h.segment hd (hl h.radius) (hu h.radius) hm hA
  exact ⟨z,hz,he,hD,fun w hw hwe => (hun w hw hwe).trans
    (hun z (closedBall_subset_closedBall h.error hz) he).symm⟩

end Band
end XXZ.Step70.Angles.Phase
end
