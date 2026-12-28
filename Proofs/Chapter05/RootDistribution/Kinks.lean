import Original56.Glue

/-!
Sums of functions with kinks (13_matching.tex:20-38, 13b_precision.tex:154-179).

`Kink.add`, `Kink.smul`: the jumps of the normal derivatives add.  `kink_of_harm`: a harmonic function has no jump.
`edge_kink_sign`: the function of `edge_kink` for the two signs σ of a row, σy < 0: A(x,y) - B(x,y+σt), σy > 0:
B(x,y-σt) - C(x,y).
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Original

theorem dir_add {f g : ℂ → ℝ} {w : ℂ} (hf : AnalyticAt ℝ f w) (hg : AnalyticAt ℝ g w) (v : ℂ) :
    dir (fun w => f w + g w) v w = dir f v w + dir g v w := by
  unfold dir
  rw [show (fun w => f w + g w) = f + g from rfl, fderiv_add hf.differentiableAt hg.differentiableAt]; rfl

theorem dir_smul {f : ℂ → ℝ} {w : ℂ} (c : ℝ) (hf : AnalyticAt ℝ f w) (v : ℂ) : dir (fun w => c * f w) v w = c * dir f v w := by
  unfold dir
  rw [fderiv_const_mul hf.differentiableAt]; rfl

theorem near_side {r : ℝ} (hr : 0 < r) (x : ℝ) : (∀ᶠ y : ℝ in 𝓝[>] 0, |(pt x y).im| < r ∧ (pt x y).im ≠ 0) ∧
    ∀ᶠ y : ℝ in 𝓝[<] 0, |(pt x y).im| < r ∧ (pt x y).im ≠ 0 := by
  constructor
  · filter_upwards [Ioo_mem_nhdsGT hr] with y hy
    rw [pt_im]; exact ⟨abs_lt.2 ⟨by linarith [hy.1], hy.2⟩, hy.1.ne'⟩
  · filter_upwards [Ioo_mem_nhdsLT (show -r < 0 by linarith)] with y hy
    rw [pt_im]; exact ⟨abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩, hy.2.ne⟩

theorem Kink.add {r : ℝ} (hr : 0 < r) {f g : ℂ → ℝ} {h k : ℝ → ℝ} (hf : Kink r f h) (hg : Kink r g k) :
    Kink r (fun w => f w + g w) fun x => h x + k x := by
  have hd : ∀ w : ℂ, |w.im| < r → w.im ≠ 0 →
      dir (fun w => f w + g w) Complex.I w = dir f Complex.I w + dir g Complex.I w := fun w h1 h2 =>
    dir_add (harm_analytic hf.harm w ⟨h1, h2⟩) (harm_analytic hg.harm w ⟨h1, h2⟩) _
  obtain ⟨P, M, hP, hM, hj⟩ := hf.jump
  obtain ⟨P', M', hP', hM', hj'⟩ := hg.jump
  refine ⟨hf.cont.add hg.cont, fun w hw => (hf.harm w hw).add (hg.harm w hw), fun R ρ hρ => ?_,
    fun x => P x + P' x, fun x => M x + M' x, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨C, hC⟩ := hf.bdd R ρ hρ
    obtain ⟨C', hC'⟩ := hg.bdd R ρ hρ
    refine ⟨C + C', fun w h1 h2 h3 => ?_⟩
    rw [hd w (h2.trans_lt hρ) h3]
    exact (abs_add_le _ _).trans (add_le_add (hC w h1 h2 h3) (hC' w h1 h2 h3))
  · refine ((hP x).add (hP' x)).congr' ?_
    filter_upwards [(near_side hr x).1] with y hy using (hd _ hy.1 hy.2).symm
  · refine ((hM x).add (hM' x)).congr' ?_
    filter_upwards [(near_side hr x).2] with y hy using (hd _ hy.1 hy.2).symm
  · have h1 := hj x
    have h2 := hj' x
    linear_combination h1 + h2

theorem Kink.smul {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} {h : ℝ → ℝ} (c : ℝ) (hf : Kink r f h) :
    Kink r (fun w => c * f w) fun x => c * h x := by
  have hd : ∀ w : ℂ, |w.im| < r → w.im ≠ 0 → dir (fun w => c * f w) Complex.I w = c * dir f Complex.I w := fun w h1 h2 =>
    dir_smul c (harm_analytic hf.harm w ⟨h1, h2⟩) _
  obtain ⟨P, M, hP, hM, hj⟩ := hf.jump
  refine ⟨hf.cont.const_mul c, fun w hw => (hf.harm w hw).const_smul (c := c), fun R ρ hρ => ?_,
    fun x => c * P x, fun x => c * M x, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨C, hC⟩ := hf.bdd R ρ hρ
    refine ⟨|c| * C, fun w h1 h2 h3 => ?_⟩
    rw [hd w (h2.trans_lt hρ) h3, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC w h1 h2 h3) (abs_nonneg _)
  · refine ((hP x).const_mul c).congr' ?_
    filter_upwards [(near_side hr x).1] with y hy using (hd _ hy.1 hy.2).symm
  · refine ((hM x).const_mul c).congr' ?_
    filter_upwards [(near_side hr x).2] with y hy using (hd _ hy.1 hy.2).symm
  · have h1 := hj x
    linear_combination c * h1

/-- A function that is harmonic on the whole strip has no jump. -/
theorem kink_of_harm {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} (hf : HarmonicOnNhd f {w | |w.im| < r}) : Kink r f fun _ => 0 := by
  have hA := harm_analytic hf
  have hc : ContinuousOn (dir f Complex.I) {w | |w.im| < r} := (dir_analytic hA Complex.I).continuousOn
  have hl : ∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) (𝓝 0) (𝓝 (dir f Complex.I (pt x 0))) := fun x =>
    (ContinuousAt.comp (f := fun y : ℝ => pt x y) (x := 0)
      (dir_analytic hA Complex.I (pt x 0) (by show |(pt x 0).im| < r; rwa [pt_im, abs_zero])).continuousAt
      (pt_cont.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).continuousAt).tendsto
  refine ⟨hA.continuousOn, fun w hw => hf w hw.1, fun R ρ hρ => ?_, _, _, fun x => (hl x).mono_left nhdsWithin_le_nhds,
    fun x => (hl x).mono_left nhdsWithin_le_nhds, fun x => by simp⟩
  have hK : IsCompact (Icc (-R) R ×ℂ Icc (-ρ) ρ) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono fun w hw => (abs_le.2 hw.2).trans_lt hρ)
  exact ⟨C, fun w h1 h2 _ => hC w ⟨abs_le.1 h1, abs_le.1 h2⟩⟩

/-- The function of 13_matching.tex:21-38 without the v terms, for the two signs of the row. -/
theorem edge_kink_sign {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {A B C : ℝ → ℝ → ℝ} {a b c d : ℝ → ℝ} (hA : Mid r A a)
    (hB : Wall t B b c) (hC : Mid r C d) (hodd : ∀ x y, |y| < t → B x (-y) = -B x y) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ f : ℂ → ℝ, Kink r f (fun x => σ / 2 * (2 * c x - a x - d x)) ∧ ∀ x y : ℝ, y ≠ 0 → |y| < r →
      f (pt x y) = if σ * y < 0 then A x y - B x (y + σ * t) else B x (y - σ * t) - C x y := by
  rcases hσ with rfl | rfl
  · obtain ⟨f, hf, he⟩ := edge_kink hr hrt hA hB hC hodd
    refine ⟨f, ?_, fun x y h1 h2 => ?_⟩
    · convert hf using 2; ring
    · rw [he x y (abs_pos.2 h1) h2, one_mul, one_mul]
      obtain ⟨h3, h4⟩ := abs_lt.1 h2
      rcases lt_or_gt_of_ne h1 with h5 | h5
      · rw [ite_eq_left h5, ite_eq_left h5, add_comm t y]
      · rw [ite_eq_right (not_lt.2 h5.le), ite_eq_right (not_lt.2 h5.le), show y - t = -(t - y) by ring,
          hodd x (t - y) (abs_lt.2 ⟨by linarith, by linarith⟩)]
        ring
  · obtain ⟨f, hf, he⟩ := edge_kink hr hrt hC hB hA hodd
    refine ⟨_, by convert hf.smul hr (-1) using 2; ring, fun x y h1 h2 => ?_⟩
    show -1 * f (pt x y) = _
    rw [he x y (abs_pos.2 h1) h2]
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    rcases lt_or_gt_of_ne h1 with h5 | h5
    · rw [ite_eq_left h5, ite_eq_right (show ¬ -1 * y < 0 by linarith), show y - -1 * t = t + y by ring]
      ring
    · rw [ite_eq_right (not_lt.2 h5.le), ite_eq_left (show -1 * y < 0 by linarith), show y + -1 * t = -(t - y) by ring,
        hodd x (t - y) (abs_lt.2 ⟨by linarith, by linarith⟩)]
      ring

#print axioms Kink.add
#print axioms kink_of_harm
#print axioms edge_kink_sign

end XXZ.AnnalsGibbs.TBA.Original
