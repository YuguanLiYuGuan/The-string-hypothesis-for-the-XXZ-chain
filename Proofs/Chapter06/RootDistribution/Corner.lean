import Original56.Hopf
import Original56.Kinks

/-!
A real point of the tie line (13b_precision.tex:144-166).

`Corner f x₀ P M`: f is continuous near x₀, harmonic there off the real line, and has the one-sided normal derivatives P, M at x₀.
`Flat g x₀ e`: the difference of two edges with opposite heights, harmonic near x₀ and zero on the real line, with the normal
derivative e.  `Flat.order`: the sign of e fixes the ordering on either side.  `tie_corner`: the jump of the normal derivative of
min(L₁,L₂) - max(L₃,L₄) is the jump of L₁ - L₃ minus (|e_Z| + |e_U|).  `Corner.pos`: the minimum principle of Hopf.
-/

set_option autoImplicit false

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Original

/-- f is continuous near the real point x₀, harmonic there for y ≠ 0, and y ↦ f(x₀+iy) has at y = 0 the right derivative P and
the left derivative M. -/
structure Corner (f : ℂ → ℝ) (x₀ P M : ℝ) : Prop where
  cont : ∀ᶠ w in 𝓝 (x₀ : ℂ), ContinuousAt f w
  harm : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → HarmonicAt f w
  up : HasDerivWithinAt (fun y : ℝ => f (pt x₀ y)) P (Ioi 0) 0
  down : HasDerivWithinAt (fun y : ℝ => f (pt x₀ y)) M (Iio 0) 0

/-- g is harmonic near x₀, zero on the real line, with the normal derivative e at x₀; if e = 0, then g = 0 near x₀. -/
structure Flat (g : ℂ → ℝ) (x₀ e : ℝ) : Prop where
  harm : HarmonicAt g (x₀ : ℂ)
  zero : ∀ᶠ x : ℝ in 𝓝 x₀, g (x : ℂ) = 0
  normal : HasDerivAt (fun y : ℝ => g (pt x₀ y)) e 0
  alt : e ≠ 0 ∨ g =ᶠ[𝓝 (x₀ : ℂ)] fun _ => 0

theorem pt_zero (x : ℝ) : pt x 0 = (x : ℂ) := by simp [pt]

/-- The normal through x₀ tends to x₀. -/
theorem pt_tendsto (x₀ : ℝ) : Tendsto (fun y : ℝ => pt x₀ y) (𝓝 0) (𝓝 (x₀ : ℂ)) := by
  have h : ContinuousAt (fun y : ℝ => pt x₀ y) 0 := (pt_cont.comp (by fun_prop : Continuous fun y : ℝ => (x₀, y))).continuousAt
  have h1 := h.tendsto
  rwa [pt_zero] at h1

/-- A neighbourhood of x₀ contains a square around x₀. -/
theorem box_of_near {p : ℂ → Prop} {x₀ : ℝ} (h : ∀ᶠ w in 𝓝 (x₀ : ℂ), p w) :
    ∃ r, 0 < r ∧ ∀ x y : ℝ, |x - x₀| < r → |y| < r → p (pt x y) := by
  have h1 : Tendsto (fun q : ℝ × ℝ => pt q.1 q.2) (𝓝 (x₀, 0)) (𝓝 (x₀ : ℂ)) := by
    have h2 := (pt_cont.continuousAt (x := (x₀, (0:ℝ)))).tendsto
    simpa only [pt_zero] using h2
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually h)
  refine ⟨r, hr, fun x y hx hy => h2 (y := (x, y)) ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  exact max_lt hx hy

/-- A square around x₀ is a neighbourhood of x₀. -/
theorem near_box {r : ℝ} (hr : 0 < r) (x₀ : ℝ) : ∀ᶠ w in 𝓝 (x₀ : ℂ), |w.re - x₀| < r ∧ |w.im| < r := by
  have c1 : Continuous fun w : ℂ => |w.re - x₀| := by fun_prop
  have c2 : Continuous fun w : ℂ => |w.im| := by fun_prop
  have h1 : IsOpen {w : ℂ | |w.re - x₀| < r ∧ |w.im| < r} := (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
  exact h1.mem_nhds ⟨by simpa using hr, by simpa using hr⟩

section Local
variable {f g : ℂ → ℝ} {x₀ P M P' M' e : ℝ}

/-- 13b_precision.tex:160-166: a function that is positive off the line and whose normal derivative does not jump upwards is
positive at x₀. -/
theorem Corner.pos (h : Corner f x₀ P M) (hJ : P ≤ M) (hp : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < f w) : 0 < f (x₀ : ℂ) := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 (h.harm.and hp)
  exact min_principle hr (fun w hw => (h1 hw.1).1 hw.2) (fun w h2 h3 => (h1 h2).2 h3) h.up h.down hJ

theorem Corner.add (h : Corner f x₀ P M) (h' : Corner g x₀ P' M') : Corner (fun w => f w + g w) x₀ (P + P') (M + M') := by
  refine ⟨?_, ?_, h.up.add h'.up, h.down.add h'.down⟩
  · filter_upwards [h.cont, h'.cont] with w h1 h2 using h1.add h2
  · filter_upwards [h.harm, h'.harm] with w h1 h2 h3 using (h1 h3).add (h2 h3)

theorem Corner.const_mul (c : ℝ) (h : Corner f x₀ P M) : Corner (fun w => c * f w) x₀ (c * P) (c * M) := by
  refine ⟨?_, ?_, h.up.const_mul c, h.down.const_mul c⟩
  · filter_upwards [h.cont] with w h1 using h1.const_mul c
  · filter_upwards [h.harm] with w h1 h3 using (h1 h3).const_smul (c := c)

theorem Corner.congr (h : Corner f x₀ P M) (hg : g =ᶠ[𝓝 (x₀ : ℂ)] f) : Corner g x₀ P M := by
  have h1 : (fun y : ℝ => g (pt x₀ y)) =ᶠ[𝓝 0] fun y => f (pt x₀ y) := (pt_tendsto x₀).eventually hg
  refine ⟨?_, ?_, h.up.congr_of_eventuallyEq (h1.filter_mono nhdsWithin_le_nhds) h1.self_of_nhds,
    h.down.congr_of_eventuallyEq (h1.filter_mono nhdsWithin_le_nhds) h1.self_of_nhds⟩
  · filter_upwards [h.cont, hg.eventuallyEq_nhds] with w h2 h3 using h2.congr h3.symm
  · filter_upwards [h.harm, hg.eventuallyEq_nhds] with w h2 h3 h4 using (harmonicAt_congr_nhds h3).2 (h2 h4)

/-- The normal derivative of a function that is harmonic at x₀. -/
theorem harm_normal (h : HarmonicAt f (x₀ : ℂ)) :
    HasDerivAt (fun y : ℝ => f (pt x₀ y)) (dir f Complex.I (x₀ : ℂ)) 0 := by
  have hA := harm_analytic (f := f) (U := {w | HarmonicAt f w}) fun w hw => hw
  have h1 := dir_y hA (x := x₀) (y := 0) (by rw [pt_zero]; exact h)
  rwa [pt_zero] at h1

theorem Corner.of_harmonic (h : HarmonicAt f (x₀ : ℂ)) : ∃ e, Corner f x₀ e e := by
  refine ⟨_, ?_, ?_, (harm_normal h).hasDerivWithinAt, (harm_normal h).hasDerivWithinAt⟩
  · filter_upwards [h.eventually] with w h1 using (_root_.HarmonicAt.analyticAt h1).continuousAt
  · filter_upwards [h.eventually] with w h1 _ using h1

/-- A function with the kink h on the line has at x₀ one-sided normal derivatives with the difference 2πh(x₀). -/
theorem Kink.corner {r : ℝ} {h : ℝ → ℝ} (K : Kink r f h) (hr : 0 < r) (x₀ : ℝ) :
    ∃ P M, Corner f x₀ P M ∧ P - M = 2 * π * h x₀ := by
  obtain ⟨P, M, hP, hM, hj⟩ := K.jump
  have hA := harm_analytic K.harm
  have ho : IsOpen {w : ℂ | |w.im| < r} := isOpen_lt (by fun_prop) continuous_const
  have h0 : ∀ᶠ w in 𝓝 (x₀ : ℂ), |w.im| < r := ho.mem_nhds (by simpa using hr)
  have hc : ContinuousAt (fun y : ℝ => f (pt x₀ y)) 0 := by
    have h1 : ContinuousAt f (pt x₀ 0) := K.cont.continuousAt (ho.mem_nhds (by simpa using hr))
    exact ContinuousAt.comp (f := fun y : ℝ => pt x₀ y) (x := 0) h1
      (pt_cont.comp (by fun_prop : Continuous fun y : ℝ => (x₀, y))).continuousAt
  have hd : ∀ y : ℝ, |y| < r → y ≠ 0 → HasDerivAt (fun y : ℝ => f (pt x₀ y)) (dir f Complex.I (pt x₀ y)) y := fun y h1 h2 =>
    dir_y hA ⟨by rwa [pt_im], by rwa [pt_im]⟩
  refine ⟨P x₀, M x₀, ⟨?_, ?_, ?_, ?_⟩, hj x₀⟩
  · filter_upwards [h0] with w hw using K.cont.continuousAt (ho.mem_nhds hw)
  · filter_upwards [h0] with w hw h2 using K.harm w ⟨hw, h2⟩
  · have hs : ∀ y ∈ Ioo 0 r, HasDerivAt (fun y : ℝ => f (pt x₀ y)) (dir f Complex.I (pt x₀ y)) y := fun y hy =>
      hd y (abs_lt.2 ⟨by linarith [hy.1], hy.2⟩) hy.1.ne'
    refine (hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 r) (fun y hy => (hs y hy).differentiableAt.differentiableWithinAt)
      hc.continuousWithinAt (Ioo_mem_nhdsGT hr) ((hP x₀).congr' ?_)).mono Ioi_subset_Ici_self
    filter_upwards [Ioo_mem_nhdsGT hr] with y hy using (hs y hy).deriv.symm
  · have hr' : -r < 0 := by linarith
    have hs : ∀ y ∈ Ioo (-r) 0, HasDerivAt (fun y : ℝ => f (pt x₀ y)) (dir f Complex.I (pt x₀ y)) y := fun y hy =>
      hd y (abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩) hy.2.ne
    refine (hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo (-r) 0)
      (fun y hy => (hs y hy).differentiableAt.differentiableWithinAt)
      hc.continuousWithinAt (Ioo_mem_nhdsLT hr') ((hM x₀).congr' ?_)).mono Iio_subset_Iic_self
    filter_upwards [Ioo_mem_nhdsLT hr'] with y hy using (hs y hy).deriv.symm

/-- 13b_precision.tex:146: the normal derivative fixes the ordering on either side. -/
theorem Flat.order (h : Flat g x₀ e) (he : 0 < e) :
    ∀ᶠ w in 𝓝 (x₀ : ℂ), (0 < w.im → 0 < g w) ∧ (w.im < 0 → g w < 0) := by
  have hA := harm_analytic (f := g) (U := {w | HarmonicAt g w}) fun w hw => hw
  have h1 : dir g Complex.I (x₀ : ℂ) = e := (harm_normal h.harm).unique h.normal
  have h2 : ∀ᶠ w in 𝓝 (x₀ : ℂ), 0 < dir g Complex.I w :=
    (dir_analytic hA Complex.I _ h.harm).continuousAt.eventually_const_lt (by rwa [h1])
  obtain ⟨r, hr, h3⟩ := box_of_near (h.harm.eventually.and h2)
  obtain ⟨s, hs, h4⟩ := Metric.eventually_nhds_iff.1 h.zero
  filter_upwards [near_box hr x₀, near_box hs x₀] with w hw hw'
  have hd : ∀ y ∈ Ioo (-r) r, HasDerivAt (fun y : ℝ => g (pt w.re y)) (dir g Complex.I (pt w.re y)) y := fun y hy =>
    dir_y hA (h3 w.re y hw.1 (abs_lt.2 hy)).1
  have hm : StrictMonoOn (fun y : ℝ => g (pt w.re y)) (Ioo (-r) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun y hy => (hd y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioo] at hy
    rw [(hd y hy).deriv]
    exact (h3 w.re y hw.1 (abs_lt.2 hy)).2
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have h5 : g (pt w.re 0) = 0 := by
    rw [pt_zero]
    exact h4 (by rw [Real.dist_eq]; exact hw'.1)
  constructor
  · intro h6
    have h7 := hm h0 (abs_lt.1 hw.2) h6
    simp only [h5, pt_eta] at h7
    exact h7
  · intro h6
    have h7 := hm (abs_lt.1 hw.2) h0 h6
    simp only [h5, pt_eta] at h7
    exact h7

theorem Flat.neg (h : Flat g x₀ e) : Flat (fun w => -g w) x₀ (-e) := by
  refine ⟨h.harm.neg, ?_, h.normal.neg, ?_⟩
  · filter_upwards [h.zero] with x hx; rw [hx, neg_zero]
  · rcases h.alt with h1 | h1
    · exact Or.inl (neg_ne_zero.2 h1)
    · right; filter_upwards [h1] with w hw; rw [hw, neg_zero]

theorem Flat.at_zero (h : Flat g x₀ e) : g (pt x₀ 0) = 0 := by rw [pt_zero]; exact h.zero.self_of_nhds

theorem Flat.abs_pos (h : Flat g x₀ e) (he : 0 < e) : Corner (fun w => |g w|) x₀ e (-e) := by
  have ho := h.order he
  have h1 := (pt_tendsto x₀).eventually ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h.harm.eventually] with w hw using (_root_.HarmonicAt.analyticAt hw).continuousAt.abs
  · filter_upwards [h.harm.eventually, eventually_eventually_nhds.2 ho] with w hw h2 h3
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · refine (harmonicAt_congr_nhds ?_).2 hw.neg
      filter_upwards [h2, (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h4] with u h5 h6
      exact abs_of_neg (h5.2 h6)
    · refine (harmonicAt_congr_nhds ?_).2 hw
      have h7 : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [h2, h7.mem_nhds h4] with u h5 h6
      exact abs_of_pos (h5.1 h6)
  · refine h.normal.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [h.at_zero, abs_zero])
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h2 h3
    exact abs_of_pos (h2.1 (by rw [pt_im]; exact h3))
  · refine h.normal.neg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [h.at_zero])
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h2 h3
    exact abs_of_neg (h2.2 (by rw [pt_im]; exact h3))

/-- The absolute value of a flat difference has the one-sided normal derivatives |e| and -|e|. -/
theorem Flat.abs (h : Flat g x₀ e) : Corner (fun w => |g w|) x₀ |e| (-|e|) := by
  rcases lt_trichotomy e 0 with he | he | he
  · have h1 := h.neg.abs_pos (neg_pos.2 he)
    simp only [abs_neg] at h1
    rwa [abs_of_neg he]
  · have h1 : g =ᶠ[𝓝 (x₀ : ℂ)] fun _ => 0 := h.alt.resolve_left fun h2 => h2 he
    have h2 : Corner (fun _ => (0:ℝ)) x₀ 0 0 := ⟨Eventually.of_forall fun _ => continuousAt_const,
      Eventually.of_forall fun _ _ => harmonicAt_const 0, hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩
    rw [he, abs_zero, neg_zero]
    refine h2.congr ?_
    filter_upwards [h1] with w hw; rw [hw, abs_zero]
  · rw [abs_of_pos he]; exact h.abs_pos he

/-- 13b_precision.tex:151-157: in the minimum half the absolute difference is subtracted, in the maximum it is added. -/
theorem tie_corner {L₁ L₂ L₃ L₄ : ℂ → ℝ} {eZ eU : ℝ} (hf : Corner (fun w => L₁ w - L₃ w) x₀ P M)
    (hZ : Flat (fun w => L₁ w - L₂ w) x₀ eZ) (hU : Flat (fun w => L₃ w - L₄ w) x₀ eU) :
    ∃ P' M' : ℝ, Corner (fun w => min (L₁ w) (L₂ w) - max (L₃ w) (L₄ w)) x₀ P' M' ∧ P' - M' = P - M - |eZ| - |eU| := by
  obtain ⟨p, hp⟩ := Corner.of_harmonic hZ.harm
  obtain ⟨q, hq⟩ := Corner.of_harmonic hU.harm
  have h := (((hf.add (hp.const_mul (-1/2))).add (hZ.abs.const_mul (-1/2))).add (hU.abs.const_mul (-1/2))).add
    (hq.const_mul (1/2))
  refine ⟨_, _, h.congr (Eventually.of_forall fun w => ?_), by ring⟩
  show min (L₁ w) (L₂ w) - max (L₃ w) (L₄ w) = _
  have h1 : min (L₁ w) (L₂ w) = L₁ w - ((L₁ w - L₂ w) + |L₁ w - L₂ w|) / 2 := by
    rcases le_total (L₁ w) (L₂ w) with h2 | h2
    · rw [min_eq_left h2, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h2, abs_of_nonneg (by linarith)]; ring
  have h3 : max (L₃ w) (L₄ w) = L₃ w + (|L₃ w - L₄ w| - (L₃ w - L₄ w)) / 2 := by
    rcases le_total (L₃ w) (L₄ w) with h2 | h2
    · rw [max_eq_right h2, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h2, abs_of_nonneg (by linarith)]; ring
  rw [h1, h3]
  ring

end Local

#print axioms Corner.pos
#print axioms Kink.corner
#print axioms Flat.order
#print axioms tie_corner

end XXZ.AnnalsGibbs.TBA.Original
