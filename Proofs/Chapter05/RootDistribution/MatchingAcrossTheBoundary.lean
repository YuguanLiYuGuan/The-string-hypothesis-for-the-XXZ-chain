import Original56.Strip
import AnnalsGibbs.ClaudeTBAPsiD

/-!
Functions that are harmonic on both sides of the real line (10_axisroots.tex:143-161, 13_matching.tex:20-38).

`kink_of`: if f is harmonic for 0 < |Im w| < r, its normal derivative is bounded on bounded sets and f(x, y) → f(x, 0) for
y → 0 on every vertical line, then f is continuous on the strip.  `Mid`: a function that is harmonic on |y| < t, vanishes for
y = 0 and whose normal derivative is bounded; `Wall`: the normal derivative has also a limit at y = t.  `edge_kink`: the function
A(x,y) - B(x,t+y) for y < 0, -C(x,y) - B(x,t-y) for y > 0, made of three such functions, has a kink at y = 0.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Original
open Har (harm_height)

/-- Continuity across the line from the bound on the normal derivative. -/
theorem kink_of {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} {h : ℝ → ℝ} (hh : HarmonicOnNhd f {w | |w.im| < r ∧ w.im ≠ 0})
    (hb : ∀ R ρ : ℝ, ρ < r → ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ R → |w.im| ≤ ρ → w.im ≠ 0 → |dir f Complex.I w| ≤ C)
    (hc : ∀ x, Tendsto (fun y => f (pt x y)) (𝓝[≠] 0) (𝓝 (f (pt x 0))))
    (hj : ∃ P M : ℝ → ℝ, (∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) (𝓝[>] 0) (𝓝 (P x))) ∧
      (∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) (𝓝[<] 0) (𝓝 (M x))) ∧ ∀ x, P x - M x = 2 * π * h x) : Kink r f h := by
  refine ⟨fun w hw => ?_, hh, hb, hj⟩
  have hA := harm_analytic hh
  by_cases h0 : w.im = 0
  swap
  · exact (hA w ⟨hw, h0⟩).continuousAt.continuousWithinAt
  -- on the real line
  obtain ⟨C₀, hC₀⟩ := hb (|w.re| + 1) (r/2) (by linarith)
  set C := max C₀ 0 with hCd
  have hC : ∀ x y : ℝ, |x| ≤ |w.re| + 1 → |y| ≤ r/2 → y ≠ 0 → |dir f Complex.I (pt x y)| ≤ C := fun x y h1 h2 h3 =>
    (hC₀ _ (by rw [pt_re]; exact h1) (by rw [pt_im]; exact h2) (by rw [pt_im]; exact h3)).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  have lip : ∀ x y : ℝ, |x| ≤ |w.re| + 1 → |y| ≤ r/2 → |f (pt x y) - f (pt x 0)| ≤ C * |y| := by
    intro x y hx hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hlim : Tendsto (fun s : ℝ => |f (pt x y) - f (pt x (s * y))|) (𝓝[>] 0) (𝓝 |f (pt x y) - f (pt x 0)|) := by
      refine (tendsto_const_nhds.sub ((hc x).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))).abs
      · have := (show Continuous fun s : ℝ => s * y by fun_prop).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using mul_ne_zero (mem_Ioi.1 hs).ne' hy0
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with s hs
    have hd : ∀ u ∈ Icc s 1,
        HasDerivWithinAt (fun u : ℝ => f (pt x (u * y))) (dir f Complex.I (pt x (u * y)) * y) (Icc s 1) u := by
      intro u hu
      have hu0 : 0 < u := hs.1.trans_le hu.1
      have h1 : |u * y| ≤ r/2 := by
        rw [abs_mul, abs_of_pos hu0]; exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hy
      have h2 : pt x (u * y) ∈ {w : ℂ | |w.im| < r ∧ w.im ≠ 0} := by
        refine ⟨?_, ?_⟩
        · rw [pt_im]; linarith
        · rw [pt_im]; exact mul_ne_zero hu0.ne' hy0
      have h3 := (dir_y hA h2).scomp u ((hasDerivAt_id u).mul_const y)
      simp only [one_mul, smul_eq_mul] at h3
      rw [mul_comm]
      exact h3.hasDerivWithinAt
    have hbd : ∀ u ∈ Icc s 1, ‖dir f Complex.I (pt x (u * y)) * y‖ ≤ C * |y| := by
      intro u hu
      have hu0 : 0 < u := hs.1.trans_le hu.1
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right (hC x _ hx ?_ (mul_ne_zero hu0.ne' hy0)) (abs_nonneg _)
      rw [abs_mul, abs_of_pos hu0]; exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hy
    have h4 := (convex_Icc s 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (left_mem_Icc.2 hs.2.le)
      (right_mem_Icc.2 hs.2.le)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hs.2)] at h4
    refine h4.trans ?_
    have : 0 ≤ C * |y| := by positivity
    nlinarith [hs.1]
  have hw0 : w = pt w.re 0 := by rw [← h0, pt_eta]
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set y₁ := min (r/2) (ε / (4 * (C + 1))) with hy₁
  have hy1 : 0 < y₁ := lt_min (by linarith) (by positivity)
  have hy2 : C * y₁ ≤ ε / 4 := by
    have h1 : (C + 1) * y₁ ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (r/2) (ε / (4 * (C + 1)))) (by positivity : 0 ≤ C + 1)
      refine this.trans_eq ?_
      field_simp
    nlinarith
  have hy3 : |y₁| ≤ r/2 := by rw [abs_of_pos hy1]; exact min_le_left _ _
  have hct : ContinuousAt (fun x : ℝ => f (pt x y₁)) w.re :=
    ContinuousAt.comp (f := fun x : ℝ => pt x y₁) (x := w.re)
      (hA (pt w.re y₁) ⟨by rw [pt_im]; linarith, by rw [pt_im]; exact hy1.ne'⟩).continuousAt
      (pt_cont.comp (by fun_prop : Continuous fun x : ℝ => (x, y₁))).continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hct (ε/4) (by linarith)
  refine ⟨min (min δ 1) y₁, lt_min (lt_min hδ one_pos) hy1, fun {v} hv => ?_⟩
  have hv1 : |v.re - w.re| < min (min δ 1) y₁ := ((Complex.abs_re_le_norm (v - w)).trans_eq (dist_eq_norm v w).symm).trans_lt hv
  have hv2 : |v.im| < min (min δ 1) y₁ := by
    have := ((Complex.abs_im_le_norm (v - w)).trans_eq (dist_eq_norm v w).symm).trans_lt hv
    rwa [Complex.sub_im, h0, sub_zero] at this
  have a1 : |v.re| ≤ |w.re| + 1 := by
    have := abs_sub_abs_le_abs_sub v.re w.re
    linarith [hv1.trans_le ((min_le_left _ _).trans (min_le_right _ _))]
  have a2 : |v.im| ≤ y₁ := (hv2.trans_le (min_le_right _ _)).le
  have b1 := lip v.re v.im a1 (a2.trans (min_le_left _ _))
  have b2 := lip v.re y₁ a1 hy3
  have b3 := lip w.re y₁ (by linarith) hy3
  have b4 := hδ' (x := v.re) (by rw [Real.dist_eq]; exact hv1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  rw [Real.dist_eq] at b4 ⊢
  rw [abs_of_pos hy1] at b2 b3
  rw [pt_eta] at b1
  have b5 : C * |v.im| ≤ ε / 4 := (mul_le_mul_of_nonneg_left a2 hC0).trans hy2
  rw [show f w = f (pt w.re 0) by rw [← hw0]]
  rw [abs_le] at b1 b2 b3
  rw [abs_lt] at b4 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- F is harmonic on |y| < t and zero for y = 0, its normal derivative is bounded and equal to πX at y = 0. -/
structure Mid (t : ℝ) (F : ℝ → ℝ → ℝ) (X : ℝ → ℝ) : Prop where
  harm : HarmonicOnNhd (fun w : ℂ => F w.re w.im) {w | |w.im| < t}
  zero : ∀ x, F x 0 = 0
  bdd : ∃ C, ∀ x y, |y| < t → |deriv (F x) y| ≤ C
  mid : ∀ x, Tendsto (deriv (F x)) (𝓝 0) (𝓝 (π * X x))

/-- The normal derivative tends also to πY at y = t. -/
structure Wall (t : ℝ) (F : ℝ → ℝ → ℝ) (X Y : ℝ → ℝ) : Prop extends Mid t F X where
  edge : ∀ x, Tendsto (deriv (F x)) (𝓝[<] t) (𝓝 (π * Y x))

theorem Mid.mono {r t : ℝ} (h : r ≤ t) {F : ℝ → ℝ → ℝ} {X : ℝ → ℝ} (W : Mid t F X) : Mid r F X where
  harm := fun w hw => W.harm w (lt_of_lt_of_le (show |w.im| < r from hw) h)
  zero := W.zero
  bdd := W.bdd.imp fun _ hC x y hy => hC x y (hy.trans_le h)
  mid := W.mid

section
variable {t : ℝ} {F : ℝ → ℝ → ℝ} {X Y : ℝ → ℝ}

theorem Mid.deriv (W : Mid t F X) (x : ℝ) {y : ℝ} (hy : |y| < t) : HasDerivAt (F x) (deriv (F x) y) y := by
  have h := dir_y (harm_analytic W.harm) (x := x) (y := y) (by show |(pt x y).im| < t; rwa [pt_im])
  simp only [pt_re, pt_im] at h
  exact h.differentiableAt.hasDerivAt

/-- F(x, y) has a limit for y → t. -/
theorem Wall.lim (W : Wall t F X Y) (h0 : 0 < t) (x : ℝ) : ∃ L, Tendsto (F x) (𝓝[<] t) (𝓝 L) := by
  obtain ⟨C, hC⟩ := W.bdd
  have hl : LipschitzOnWith (Real.toNNReal C) (F x) (Ioo (-t) t) := by
    refine (convex_Ioo _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun y => _root_.deriv (F x) y)
      (fun y hy => (W.deriv x (abs_lt.2 hy)).hasDerivWithinAt) fun y hy => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact (hC x y (abs_lt.2 hy)).trans (Real.le_coe_toNNReal C)
  obtain ⟨g, hg, he⟩ := hl.extend_real
  refine ⟨g t, (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show -t < t by linarith)] with y hy using (he hy).symm

/-- The function of 10_axisroots.tex:146-152: it has a kink on the line y = 0, with jump π(2Y_B - X_A - X_C) of ∂_y. -/
theorem edge_kink {r : ℝ} (hr : 0 < r) (hrt : r ≤ t) {A B C : ℝ → ℝ → ℝ} {a b c d : ℝ → ℝ} (hA : Mid r A a) (hB : Wall t B b c)
    (hC : Mid r C d) (hodd : ∀ x y, |y| < t → B x (-y) = -B x y) :
    ∃ f : ℂ → ℝ, Kink r f (fun x => (2 * c x - a x - d x) / 2) ∧ ∀ x y, 0 < |y| → |y| < r →
      f (pt x y) = if y < 0 then A x y - B x (t + y) else -C x y - B x (t - y) := by
  classical
  have ht : 0 < t := hr.trans_le hrt
  choose E hE using hB.lim ht
  set f : ℂ → ℝ := fun w => if w.im = 0 then -E w.re else if w.im < 0 then A w.re w.im - B w.re (w.im + t) else
    -C w.re w.im + B w.re (w.im + -t) with hf
  have f0 : ∀ x, f (pt x 0) = -E x := fun x => by simp only [hf, pt_im, pt_re, ite_true]
  have fn : ∀ x y, y < 0 → f (pt x y) = A x y - B x (t + y) := fun x y hy => by
    simp only [hf, pt_im, pt_re]; rw [ite_eq_right hy.ne, ite_eq_left hy, add_comm y t]
  have fp : ∀ x y, 0 < y → y < r → f (pt x y) = -C x y - B x (t - y) := fun x y hy hy' => by
    simp only [hf, pt_im, pt_re]; rw [ite_eq_right hy.ne', ite_eq_right (not_lt.2 hy.le)]
    have := hodd x (t - y) (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [show y + -t = -(t - y) by ring, this]; ring
  have hsn : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hsp : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hh : HarmonicOnNhd f {w | |w.im| < r ∧ w.im ≠ 0} := by
    rintro w ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    rcases lt_or_gt_of_ne h2 with h5 | h5
    · have k := (hA.harm w h1).sub (harm_height hB.harm t w (show |w.im + t| < t from abs_lt.2 ⟨by linarith, by linarith⟩))
      refine (harmonicAt_congr_nhds ?_).1 k
      filter_upwards [hsn.mem_nhds h5] with v hv
      have hv' : v.im < 0 := hv
      simp only [hf, Pi.sub_apply]; rw [ite_eq_right hv'.ne, ite_eq_left hv']
    · have k := (hC.harm w h1).neg.add
        (harm_height hB.harm (-t) w (show |w.im + -t| < t from abs_lt.2 ⟨by linarith, by linarith⟩))
      refine (harmonicAt_congr_nhds ?_).1 k
      filter_upwards [hsp.mem_nhds h5] with v hv
      have hv' : 0 < v.im := hv
      simp only [hf, Pi.add_apply, Pi.neg_apply]; rw [ite_eq_right hv'.ne', ite_eq_right (not_lt.2 hv'.le)]
  have hAn := harm_analytic hh
  have dn : ∀ x y, -r < y → y < 0 → dir f Complex.I (pt x y) = deriv (A x) y - deriv (B x) (t + y) := fun x y h1 h2 => by
    have k1 := dir_y hAn (x := x) (y := y) ⟨by rw [pt_im]; exact abs_lt.2 ⟨h1, by linarith⟩, by rw [pt_im]; exact h2.ne⟩
    have k2 := (hA.deriv x (abs_lt.2 ⟨h1, by linarith⟩ : |y| < r)).sub
      ((hB.deriv x (abs_lt.2 ⟨by linarith, by linarith⟩ : |t + y| < t)).comp_const_add t y)
    refine k1.unique (k2.congr_of_eventuallyEq ?_)
    filter_upwards [gt_mem_nhds h2] with v hv using fn x v hv
  have dp : ∀ x y, 0 < y → y < r → dir f Complex.I (pt x y) = -deriv (C x) y + deriv (B x) (t - y) := fun x y h1 h2 => by
    have k1 := dir_y hAn (x := x) (y := y) ⟨by rw [pt_im]; exact abs_lt.2 ⟨by linarith, h2⟩, by rw [pt_im]; exact h1.ne'⟩
    have k2 := (hC.deriv x (abs_lt.2 ⟨by linarith, h2⟩ : |y| < r)).neg.sub
      ((hB.deriv x (abs_lt.2 ⟨by linarith, by linarith⟩ : |t - y| < t)).comp_const_sub t y)
    rw [sub_neg_eq_add] at k2
    refine k1.unique (k2.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds h1, gt_mem_nhds h2] with v hv hv' using fp x v hv hv'
  have tn : Tendsto (fun y : ℝ => t + y) (𝓝[<] 0) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (show Continuous fun y : ℝ => t + y by fun_prop).tendsto 0
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using add_lt_of_neg_right t hy
  have tp : Tendsto (fun y : ℝ => t - y) (𝓝[>] 0) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (show Continuous fun y : ℝ => t - y by fun_prop).tendsto 0
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using sub_lt_self t hy
  have z0 : ∀ {G : ℝ → ℝ → ℝ} {u : ℝ → ℝ}, Mid r G u → ∀ x, Tendsto (G x) (𝓝 0) (𝓝 0) := fun {G u} W x => by
    have := (W.deriv x (by simpa using hr : |(0:ℝ)| < r)).continuousAt.tendsto
    rwa [W.zero] at this
  obtain ⟨CA, hCA⟩ := hA.bdd
  obtain ⟨CB, hCB⟩ := hB.bdd
  obtain ⟨CC, hCC⟩ := hC.bdd
  refine ⟨f, kink_of hr hh (fun R ρ hρ => ⟨max (CA + CB) (CC + CB), fun w _ h2 h3 => ?_⟩) (fun x => ?_)
    ⟨fun x => π * c x - π * d x, fun x => π * a x - π * c x, fun x => ?_, fun x => ?_, fun x => by ring⟩, fun x y h1 h2 => ?_⟩
  · obtain ⟨h4, h5⟩ := abs_lt.1 (h2.trans_lt hρ)
    rw [← pt_eta w]
    rcases lt_or_gt_of_ne h3 with h6 | h6
    · rw [dn _ _ h4 h6]
      refine (abs_sub _ _).trans (le_max_of_le_left (add_le_add (hCA _ _ (h2.trans_lt hρ)) (hCB _ _ ?_)))
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · rw [dp _ _ h6 h5]
      refine (abs_add_le _ _).trans (le_max_of_le_right (add_le_add ?_ (hCB _ _ ?_)))
      · rw [abs_neg]; exact hCC _ _ (h2.trans_lt hρ)
      · exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [f0, ← nhdsLT_sup_nhdsGT, tendsto_sup]
    constructor
    · have k := (((z0 hA x).mono_left nhdsWithin_le_nhds).sub ((hE x).comp tn))
      rw [zero_sub] at k
      refine k.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (fn x y hy).symm
    · have k := (((z0 hC x).mono_left nhdsWithin_le_nhds).neg.sub ((hE x).comp tp))
      rw [neg_zero, zero_sub] at k
      refine k.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with y hy using (fp x y hy.1 hy.2).symm
  · have k := ((hC.mid x).mono_left nhdsWithin_le_nhds).neg.add ((hB.edge x).comp tp)
    refine (k.congr' ?_).trans_eq ?_
    · filter_upwards [Ioo_mem_nhdsGT hr] with y hy using (dp x y hy.1 hy.2).symm
    · congr 1; ring
  · have k := ((hA.mid x).mono_left nhdsWithin_le_nhds).sub ((hB.edge x).comp tn)
    refine k.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show -r < 0 by linarith)] with y hy using (dn x y hy.1 hy.2).symm
  · obtain ⟨h3, h4⟩ := abs_lt.1 h2
    rcases lt_or_gt_of_ne (abs_pos.1 h1) with h5 | h5
    · rw [ite_eq_left h5]; exact fn x y h5
    · rw [ite_eq_right (not_lt.2 h5.le)]; exact fp x y h5 h4

end

#print axioms kink_of
#print axioms edge_kink

end XXZ.AnnalsGibbs.TBA.Original
