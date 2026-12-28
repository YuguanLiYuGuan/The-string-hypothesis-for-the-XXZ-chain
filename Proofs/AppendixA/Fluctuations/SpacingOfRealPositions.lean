import XXZ.PhaseFourGAnglePhaseConverse
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! 117B Appendix C, Lemma C.3 (phase-zeros).
Mathlib v4.36.0, fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0),
https://github.com/leanprover-community/mathlib4
provides the real mean value theorem (exists_hasDerivAt_eq_slope),
HasDerivAt.real_of_complex and the convexity of complex half-planes.
The project proofs in PhaseFourGAngleAssignmentComparison, PhaseZeros,
PhaseBoundary and PhaseConverse provide the integer increment, local
inverse, exponential identities and the estimate on the unit disc. -/

noncomputable section
namespace XXZ.Paper117B.PhaseZero
open Real Set Metric Filter
open Step70.Angles Step70.Angles.Phase
open scoped Topology
set_option maxHeartbeats 700000

def rectangle (L R D H : ℝ) : Set ℂ := {z | z.re ∈ Ioo L R ∧ z.im ∈ Ioo D H}

structure Hyp (p : ℂ → ℂ) (L R D H b M E : ℝ) : Prop where
  axis : (0 : ℝ) ∈ Ioo D H
  pos : 0 < b
  diff : ∀ z ∈ rectangle L R D H, DifferentiableAt ℂ p z
  lower : ∀ z ∈ rectangle L R D H, b ≤ (deriv p z).re
  upper : ∀ z ∈ rectangle L R D H, ‖deriv p z‖ ≤ M
  error : ∀ x ∈ Ioo L R, |(p x).im| ≤ E

variable {p : ℂ → ℂ} {L R D H b M E n σ x y r : ℝ} {w z : ℂ}

theorem rectangle_convex (L R D H : ℝ) : Convex ℝ (rectangle L R D H) :=
  ((convex_halfSpace_re_gt L).inter (convex_halfSpace_re_lt R)).inter
    ((convex_halfSpace_im_gt D).inter (convex_halfSpace_im_lt H))

namespace Hyp
variable (h : Hyp p L R D H b M E)
include h

theorem real_mem (hx : x ∈ Ioo L R) : (x : ℂ) ∈ rectangle L R D H :=
  ⟨hx,h.axis⟩

theorem M_pos (hz : z ∈ rectangle L R D H) : 0 < M :=
  h.pos.trans_le (((h.lower z hz).trans (Complex.re_le_norm _)).trans (h.upper z hz))

theorem disc (hr : 0 < r) (hsub : closedBall w r ⊆ rectangle L R D H) :
    Disc p w r b M :=
  ⟨hr,h.pos,fun z hz => h.diff z (hsub hz),fun z hz => h.lower z (hsub hz),
    fun z hz => h.upper z (hsub hz)⟩

/-- On the segment from w to z, normalize the phase difference by the
complex displacement. Its real derivative is the real part of p'. -/
theorem secant (hz : z ∈ rectangle L R D H) (hw : w ∈ rectangle L R D H) :
    ∃ q : ℂ, b ≤ q.re ∧ p z - p w = q * (z-w) := by
  by_cases he : z = w
  · subst z
    exact ⟨deriv p w,h.lower w hw,by simp⟩
  have hne := sub_ne_zero.mpr he
  let u (t : ℂ) := w + t*(z-w)
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t ∈ rectangle L R D H := by
    have hh := rectangle_convex L R D H hw hz (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    rw [Complex.real_smul,Complex.real_smul] at hh
    have ha : u t = ((↑(1-t:ℝ):ℂ)*w + (t:ℂ)*z) := by unfold u; push_cast; ring
    rwa [ha]
  let g (t : ℝ) := ((p (u t)-p w)/(z-w)).re
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (deriv p (u t)).re t := by
    have ha : HasDerivAt u (z-w) (t:ℂ) := by
      simpa only [one_mul] using (((hasDerivAt_id' (t:ℂ)).mul_const (z-w)).const_add w)
    have hb := (((h.diff _ (hu t ht)).hasDerivAt.comp (t:ℂ) ha).sub_const (p w)).div_const (z-w)
    rw [mul_div_cancel_right₀ _ hne] at hb
    exact hb.real_of_complex
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope g (fun s : ℝ => (deriv p (u s)).re)
    zero_lt_one (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  refine ⟨(p z - p w)/(z-w),?_,(div_mul_cancel₀ _ hne).symm⟩
  have hh := (h.lower _ (hu t (Ioo_subset_Icc_self ht))).trans_eq ht'
  simpa [g,u] using hh

theorem lower_dist (hz : z ∈ rectangle L R D H) (hw : w ∈ rectangle L R D H) :
    b * dist z w ≤ dist (p z) (p w) := by
  obtain ⟨q,hq,he⟩ := h.secant hz hw
  rw [dist_eq_norm,dist_eq_norm,he,norm_mul]
  exact mul_le_mul_of_nonneg_right (hq.trans (Complex.re_le_norm q)) (norm_nonneg _)

theorem upper_dist (hz : z ∈ rectangle L R D H) (hw : w ∈ rectangle L R D H) :
    dist (p z) (p w) ≤ M * dist z w := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (rectangle_convex L R D H).norm_image_sub_le_of_norm_deriv_le h.diff h.upper hw hz

theorem inj : InjOn p (rectangle L R D H) := by
  intro z hz w hw he
  have hd := h.lower_dist hz hw
  rw [he,dist_self] at hd
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hd h.pos) dist_nonneg)

/-- Distinct positions give a nonzero integer increment of the scaled real phase. -/
theorem spacing (hn : 0 < n) (hx : x ∈ Ioo L R) (hy : y ∈ Ioo L R)
    (hX : Booking.Numbered (fun t : ℝ => (p t).re) n x)
    (hY : Booking.Numbered (fun t : ℝ => (p t).re) n y) (hne : x ≠ y) :
    1/(n*M) ≤ dist x y := by
  have hi : Booking.OnInterval (fun t : ℝ => (p t).re) (min x y) (max x y) M := by
    intro t ht
    have ht' : t ∈ Ioo L R :=
      ⟨(lt_min hx.1 hy.1).trans_le ht.1,ht.2.trans_lt (max_lt hx.2 hy.2)⟩
    have ht'' := h.real_mem ht'
    rw [(h.diff _ ht'').hasDerivAt.real_of_complex.deriv]
    exact ⟨h.pos.trans_le (h.lower _ ht''),(Complex.re_le_norm _).trans (h.upper _ ht'')⟩
  obtain ⟨_,d,_,_,_,h0,hd⟩ := hi.increment hn left_mem_uIcc right_mem_uIcc hX hY
    (le_refl (n*|y-x|))
  have h1 : (1:ℝ) ≤ |(d:ℝ)| := by
    have h2 : (1:ℤ) ≤ |d| := by have : (0:ℤ) < |d| := abs_pos.mpr (h0 hne); omega
    exact_mod_cast h2
  rw [div_le_iff₀ (mul_pos hn (h.M_pos (h.real_mem hx))),dist_comm,Real.dist_eq]
  exact (h1.trans hd).trans_eq (by ring)

/-- The image of a closed disc is compact. Each of its points at
distance less than br from p w has an interior preimage by lower_dist.
The local inverse theorem of Step 70 therefore makes this intersection
open in the target disc. Connectedness yields the full radius br. -/
theorem ball_image (hr : 0 < r) (hsub : closedBall w r ⊆ rectangle L R D H) :
    ball (p w) (b*r) ⊆ p '' ball w r := by
  let S := p '' closedBall w r
  let V := ball (p w) (b*r)
  have hc : IsClosed S := ((isCompact_closedBall w r).image_of_continuousOn
    (show ContinuousOn p (closedBall w r) from fun a ha =>
      (h.diff a (hsub ha)).continuousAt.continuousWithinAt)).isClosed
  have hw := mem_closedBall_self (x:=w) hr.le
  have inside (a : ℂ) (ha : a ∈ closedBall w r) (hp : p a ∈ V) :
      a ∈ ball w r :=
    mem_ball.mpr (lt_of_mul_lt_mul_left
      ((h.lower_dist (hsub ha) (hsub hw)).trans_lt (mem_ball.mp hp)) h.pos.le)
  have hi (v : ℂ) (hv : v ∈ V) (hs : v ∈ S) : v ∈ interior S := by
    obtain ⟨a,ha,rfl⟩ := hs
    let δ := r - dist a w
    have hδ : 0 < δ := sub_pos.mpr (mem_ball.mp (inside a ha hv))
    have hsmall : closedBall a δ ⊆ closedBall w r :=
      closedBall_subset_closedBall' (by unfold δ; linarith)
    have hd := h.disc hδ (hsmall.trans hsub)
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨b/2*δ,mul_pos (half_pos h.pos) hδ,?_⟩
    intro t ht
    obtain ⟨c,⟨hc',he⟩,_⟩ := hd.exists_eq (y:=t)
      (by rw [dist_comm]; exact (mem_ball.mp ht).le)
    exact ⟨c,hsmall hc',he⟩
  have hp : p w ∈ V := mem_ball_self (mul_pos h.pos hr)
  have hcover : V ⊆ interior S ∪ Sᶜ := by
    intro v hv
    by_cases hs : v ∈ S
    · exact Or.inl (hi v hv hs)
    · exact Or.inr hs
  intro v hv
  have hs : v ∈ S := by
    by_contra he
    obtain ⟨a,_,ha,hc'⟩ := (convex_ball (p w) (b*r)).isPreconnected _ _
      isOpen_interior hc.isOpen_compl hcover
      ⟨p w,hp,hi _ hp ⟨w,hw,rfl⟩⟩ ⟨v,hv,he⟩
    exact hc' (interior_subset ha)
  obtain ⟨a,ha,rfl⟩ := hs
  exact ⟨a,inside a ha hv,rfl⟩

/-- The margin is the minimum of the distances to the four sides.
Uniqueness is asserted on the prescribed level in the entire rectangle. -/
theorem position (hs : σ = 1 ∨ σ = -1) (hn : 0 < n) (hx : x ∈ Ioo L R)
    (hX : Booking.Numbered (fun t : ℝ => (p t).re) n x)
    (hm : E/b < min (min (x-L) (R-x)) (min (-D) H)) :
    ∃ z ∈ rectangle L R D H, p z = ((p x).re : ℂ) ∧ dist z (x:ℂ) ≤ E/b ∧
      1 + exponential σ n p z = 0 ∧ deriv (fun a => 1 + exponential σ n p a) z ≠ 0 ∧
      ∀ v ∈ rectangle L R D H, p v = ((p x).re : ℂ) → v = z := by
  obtain ⟨r,hr,hm'⟩ := exists_between hm
  have hp : 0 < r := lt_of_le_of_lt
    (div_nonneg ((abs_nonneg _).trans (h.error x hx)) h.pos.le) hr
  have hsub : closedBall (x:ℂ) r ⊆ rectangle L R D H := by
    simp only [lt_min_iff] at hm'
    intro a ha
    have hh := mem_closedBall.mp ha
    rw [dist_eq_norm] at hh
    have h1 := abs_le.mp ((Complex.abs_re_le_norm _).trans hh)
    have h2 := abs_le.mp ((Complex.abs_im_le_norm _).trans hh)
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at h1 h2
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hy : dist ((p x).re : ℂ) (p x) ≤ E := by
    have he : p x - ((p x).re : ℂ) = ((p x).im : ℂ)*Complex.I := by
      rw [sub_eq_iff_eq_add',Complex.re_add_im]
    rw [dist_comm,dist_eq_norm,he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact h.error x hx
  have hlt : E < b*r := by rw [mul_comm]; exact (div_lt_iff₀ h.pos).mp hr
  obtain ⟨z,hz,he⟩ := h.ball_image hp hsub (mem_ball.mpr (hy.trans_lt hlt))
  have hz' := hsub (ball_subset_closedBall hz)
  refine ⟨z,hz',he,?_,?_,(h.disc hp hsub).simple hs hn (ball_subset_closedBall hz)
    Filter.EventuallyEq.rfl,fun v hv hv' => h.inj hv hz' (hv'.trans he.symm)⟩
  · rw [le_div_iff₀ h.pos,mul_comm]
    exact (h.lower_dist hz' (h.real_mem hx)).trans (by rw [he]; exact hy)
  · obtain ⟨k,hk⟩ := hX
    rw [exponential,he,exponential_half hs (y:=(p x).re) (n:=n) (m:=k) hk,add_neg_cancel]

/-- When p z is real, the imaginary part of the secant identity
along the vertical segment controls the height of z. -/
theorem height (hz : z ∈ rectangle L R D H) (hi : (p z).im = 0) :
    |z.im| ≤ E/b := by
  obtain ⟨q,hq,he⟩ := h.secant hz (h.real_mem hz.1)
  have hh := congrArg Complex.im he
  simp only [Complex.sub_im,hi,Complex.mul_im,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,sub_zero,sub_self,mul_zero,add_zero,zero_sub] at hh
  rw [le_div_iff₀ h.pos,mul_comm]
  calc
    _ ≤ q.re * |z.im| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    _ = |q.re * z.im| := by rw [abs_mul,abs_of_pos (h.pos.trans_le hq)]
    _ ≤ E := by rw [← hh,abs_neg]; exact h.error _ hz.1

theorem horizontal (hx : x ∈ Ioo L R) (hy : y ∈ Ioo L R) (hxy : x ≤ y) :
    b * (y-x) ≤ (p y).re - (p x).re := by
  obtain ⟨q,hq,he⟩ := h.secant (h.real_mem hy) (h.real_mem hx)
  rw [← Complex.sub_re,he,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_im,
    sub_self,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hxy)

/-- The horizontal interval may be a singleton when E = 0. -/
theorem converse (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hz : z ∈ rectangle L R D H) (he : 1 + exponential σ n p z = 0)
    (hm : M*E/b^2 < min (z.re-L) (R-z.re)) :
    |z.im| ≤ E/b ∧ ∃ x ∈ Ioo L R,
      Booking.Numbered (fun t : ℝ => (p t).re) n x ∧ p z = ((p x).re : ℂ) ∧
      dist x z.re ≤ M*E/b^2 ∧ dist z (x:ℂ) ≤ E/b := by
  obtain ⟨hi,hk⟩ := exponential_negative hs hn (p:=p) (z:=z)
    (eq_neg_of_add_eq_zero_right he)
  have hy := h.height hz hi
  refine ⟨hy,?_⟩
  let δ := M*E/b^2
  have hM := h.M_pos hz
  have hE := (abs_nonneg _).trans (h.error _ hz.1)
  have hb := h.pos
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hdist : dist z (z.re:ℂ) = |z.im| := by
    have he' : z - (z.re:ℂ) = (z.im:ℂ)*Complex.I := by
      rw [sub_eq_iff_eq_add',Complex.re_add_im]
    rw [dist_eq_norm,he',norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hbound : |(p z).re - (p z.re).re| ≤ b*δ := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← dist_eq_norm]
    refine (h.upper_dist hz (h.real_mem hz.1)).trans ?_
    rw [hdist]
    exact (mul_le_mul_of_nonneg_left hy hM.le).trans_eq (by unfold δ; field_simp)
  have hleft := (lt_min_iff.mp hm).1
  have hright := (lt_min_iff.mp hm).2
  have hsub : Icc (z.re-δ) (z.re+δ) ⊆ Ioo L R :=
    Icc_subset_Ioo (by change L < z.re-δ; unfold δ; linarith)
      (by change z.re+δ < R; unfold δ; linarith)
  have horder : z.re-δ ≤ z.re+δ := by linarith
  have hl := h.horizontal (hsub (left_mem_Icc.mpr horder)) hz.1 (by linarith)
  have hu := h.horizontal hz.1 (hsub (right_mem_Icc.mpr horder)) (by linarith)
  have hc : ContinuousOn (fun t : ℝ => (p t).re) (Icc (z.re-δ) (z.re+δ)) :=
    fun t ht => (h.diff _ (h.real_mem (hsub ht))).hasDerivAt.real_of_complex.continuousAt.continuousWithinAt
  obtain ⟨x,hx,hv⟩ := intermediate_value_Icc horder hc
    (show (p z).re ∈ Icc (p (z.re-δ:ℝ)).re (p (z.re+δ:ℝ)).re from by
      rw [abs_le] at hbound
      exact ⟨by linarith,by linarith⟩)
  change (p x).re = (p z).re at hv
  refine ⟨x,hsub hx,?_,?_,?_,?_⟩
  · unfold Booking.Numbered
    simpa only [hv] using hk
  · exact Complex.ext hv.symm hi
  · change dist x z.re ≤ δ
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · rw [le_div_iff₀ hb,mul_comm]
    refine (h.lower_dist hz (h.real_mem (hsub hx))).trans ?_
    have hz' : p z - p x = -((p x).im:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [hv,hi]
    rw [dist_eq_norm,hz',norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact h.error _ (hsub hx)

/-- In the normalized variable t, the new phase is n * p (w + r*t).
Its derivative has real part at least nbr. The earlier estimate with
frequency one and radius parameter one now gives the constant 1/4. -/
theorem away (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hsub : closedBall w r ⊆ rectangle L R D H)
    (hfree : ∀ z ∈ ball w r, 1 + exponential σ n p z ≠ 0) :
    1/4 * min 1 (n*b*r) ≤ ‖1 + exponential σ n p w‖ / max 1 ‖exponential σ n p w‖ := by
  have hmax : 0 < max 1 ‖exponential σ n p w‖ := zero_lt_one.trans_le (le_max_left _ _)
  rcases le_or_gt r 0 with hr|hr
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (mul_pos hn h.pos).le hr)))
      (div_nonneg (norm_nonneg _) hmax.le)
  let u (t : ℂ) := w + (r:ℂ)*t
  let q (t : ℂ) := (n:ℂ)*p (u t)
  let ψ (t : ℂ) := exponential σ n p (u t)
  have hd (t : ℂ) : dist (u t) w = r * dist t 0 := by
    unfold u
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,dist_zero_right]
  have hmem (t : ℂ) (ht : t ∈ closedBall 0 (1/2)) : u t ∈ rectangle L R D H := by
    apply hsub
    rw [mem_closedBall,hd]
    exact mul_le_of_le_one_right hr.le ((mem_closedBall.mp ht).trans (by norm_num))
  have hder (t : ℂ) (ht : t ∈ closedBall 0 (1/2)) :
      HasDerivAt q ((n:ℂ)*(deriv p (u t)*r)) t := by
    have hu : HasDerivAt u (r:ℂ) t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (r:ℂ)).const_add w)
    exact ((h.diff _ (hmem t ht)).hasDerivAt.comp t hu).const_mul _
  have hdisc : Disc q 0 (1/2) (n*b*r) (n*M*r) := by
    refine ⟨by norm_num,mul_pos (mul_pos hn h.pos) hr,
      fun t ht => (hder t ht).differentiableAt,?_,?_⟩
    · intro t ht
      rw [(hder t ht).deriv]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.lower _ (hmem t ht)) hn.le) hr.le
    · intro t ht
      rw [(hder t ht).deriv,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hn,abs_of_pos hr,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.upper _ (hmem t ht)) hn.le) hr.le
  have he (t : ℂ) (_ht : t ∈ closedBall 0 (1/2)) : ψ t = exponential σ 1 q t := by
    unfold ψ exponential q
    rw [Complex.ofReal_one,mul_one,mul_assoc (σ:ℂ) (n:ℂ)]
  have hsep (t : ℂ) (ht : 1 + ψ t = 0) : 1 ≤ dist t 0 := by
    by_contra! ht'
    exact hfree (u t) (mem_ball.mpr ((hd t).trans_lt (mul_lt_of_lt_one_right hr ht'))) ht
  have hresult := hdisc.boundary_estimate (η:=1) hs le_rfl le_rfl he hsep
  rw [show ψ 0 = exponential σ n p w by simp [ψ,u],mul_one] at hresult
  rw [le_div_iff₀ hmax,show 1/4 * min 1 (n*b*r) = min 1 (n*b*r) / 4 by ring]
  exact hresult

end Hyp
end XXZ.Paper117B.PhaseZero
end
