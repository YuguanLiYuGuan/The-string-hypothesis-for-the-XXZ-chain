import Original56.AxisGap
import Original56.EdgeOffB

/-!
The second form of the argument at a tie: B is superharmonic across the tie, because the jump of its normal derivative is not
positive, and its minimum cannot be zero in the interior (13b_precision.tex:163-166).

* `super_of_jump`: f is continuous on a closed disc, harmonic inside off the real line, and the jump of its normal derivative is
  not positive at the real points inside.  Then f lies above every function that is harmonic in the disc, continuous on the
  closed disc and not larger than f on the circle.
* `SuperAt f x₀`: f is continuous near the real point x₀ and has this property for all closed discs in one neighbourhood of x₀.
  `Corner.super`: it follows from the jumps.
* `SuperAt.pos`: the minimum principle, without Hopf's lemma: if f > 0 for small y ≠ 0, then f(x₀) > 0.
* `super_isotropic`, `super_easyAxis` (Δ ≥ 1), `super_plane` (Δ < 1): B is superharmonic across each tie.
* `tieL_pos`, `tieC_pos`, `tieW_pos`: hence B > 0 at each tie; a second proof of `tie_isotropic_hopf`, `tie_easyAxis_hopf` and
  `tie_pos_row` without Hopf's lemma.

Proof of `super_of_jump`: if f - h has a negative minimum, then f - h - ε(|w-c|² + |Im w|) has its minimum inside for small
ε > 0.  Off the real line this contradicts the mean value property; on it the two one-sided normal derivatives give P - M ≥ 2ε.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace Metric
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original

section General
variable {f h : ℂ → ℝ} {c : ℂ} {R x₀ : ℝ}

theorem abs_im_harm {w : ℂ} (hw : w.im ≠ 0) : HarmonicAt (fun w : ℂ => |w.im|) w := by
  have h1 : HarmonicAt (fun w : ℂ => w.im) w := analyticAt_id.harmonicAt_im
  rcases hw.lt_or_gt with h0 | h0
  · refine (harmonicAt_congr_nhds ?_).2 h1.neg
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h0] with v hv using abs_of_neg hv
  · refine (harmonicAt_congr_nhds ?_).2 h1
    have h2 : IsOpen {v : ℂ | (0:ℝ) < v.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [h2.mem_nhds h0] with v hv using abs_of_pos hv

/-- At a minimum of f - h - ε((y-a)² + |y|) on the normal the jump P - M of f_y is at least 2ε. -/
theorem jump_min {x P M ε a δ : ℝ} (hP : HasDerivWithinAt (fun y : ℝ => f (pt x y)) P (Ioi 0) 0)
    (hM : HasDerivWithinAt (fun y : ℝ => f (pt x y)) M (Iio 0) 0) (hh : HarmonicAt h (x : ℂ)) (hδ : 0 < δ)
    (hmin : ∀ y : ℝ, |y| < δ → f (pt x 0) - h (pt x 0) - ε * a^2 ≤ f (pt x y) - h (pt x y) - ε * ((y - a)^2 + |y|)) :
    2 * ε ≤ P - M := by
  have hneg : HasDerivWithinAt (fun y : ℝ => -y) (-1) (Ioi 0) 0 := (hasDerivAt_neg 0).hasDerivWithinAt
  have m1 : HasDerivWithinAt (fun y : ℝ => f (pt x (-y))) (-M) (Ioi 0) 0 := by
    have h1 := HasDerivWithinAt.scomp (t' := Iio 0) (0 : ℝ) (h := fun y : ℝ => -y) (h' := -1) (g₁ := fun y : ℝ => f (pt x y))
      (g₁' := M) (by simpa using hM) hneg (fun y hy => by simpa using hy)
    simpa [Function.comp_def] using h1
  have k1 := (harm_normal hh).hasDerivWithinAt (s := Ioi 0)
  have k2 : HasDerivWithinAt (fun y : ℝ => h (pt x (-y))) (-(dir h Complex.I (x : ℂ))) (Ioi 0) 0 := by
    have h1 := HasDerivWithinAt.scomp (t' := Iio 0) (0 : ℝ) (h := fun y : ℝ => -y) (h' := -1) (g₁ := fun y : ℝ => h (pt x y))
      (g₁' := dir h Complex.I (x : ℂ)) (by simpa using (harm_normal hh).hasDerivWithinAt) hneg (fun y hy => by simpa using hy)
    simpa [Function.comp_def] using h1
  have k3 : HasDerivWithinAt (fun y : ℝ => ε * (2 * y^2 + 2 * y) + 2 * (f (pt x 0) - h (pt x 0))) (ε * 2) (Ioi 0) 0 := by
    have h1 : HasDerivAt (fun y : ℝ => ε * (2 * y^2 + 2 * y) + 2 * (f (pt x 0) - h (pt x 0)))
        (ε * (2 * (2 * (0:ℝ)^1 * 1) + 2 * 1)) 0 :=
      ((((hasDerivAt_id (0:ℝ)).pow 2).const_mul 2).add ((hasDerivAt_id (0:ℝ)).const_mul 2)).const_mul ε |>.add_const _
    convert h1.hasDerivWithinAt using 1
    ring
  have h2 := le_deriv_right (k := 0) hδ (fun y y0 y1 => ?_) ?_ (((hP.add m1).sub (k1.add k2)).sub k3)
  · linarith
  · have a1 := hmin y (by rwa [abs_of_pos y0])
    have a2 := hmin (-y) (by rwa [abs_neg, abs_of_pos y0])
    rw [abs_of_pos y0] at a1
    rw [abs_neg, abs_of_pos y0] at a2
    simp only [Pi.add_apply, Pi.sub_apply]
    nlinarith
  · simp only [Pi.add_apply, Pi.sub_apply, neg_zero]
    ring

/-- **A function whose normal derivative does not jump upwards is superharmonic** (13b_precision.tex:163-166). -/
theorem super_of_jump (hf : ContinuousOn f (closedBall c R)) (h2 : ∀ w ∈ ball c R, w.im ≠ 0 → HarmonicAt f w)
    (h3 : ∀ x : ℝ, (x : ℂ) ∈ ball c R → ∃ P M : ℝ, P ≤ M ∧ HasDerivWithinAt (fun y : ℝ => f (pt x y)) P (Ioi 0) 0 ∧
      HasDerivWithinAt (fun y : ℝ => f (pt x y)) M (Iio 0) 0)
    (hh : ContinuousOn h (closedBall c R)) (h1 : HarmonicOnNhd h (ball c R)) (h4 : ∀ w ∈ sphere c R, h w ≤ f w) :
    ∀ w ∈ closedBall c R, h w ≤ f w := by
  by_contra h5
  push Not at h5
  obtain ⟨w₀, hw₀, h6⟩ := h5
  set q : ℂ → ℝ := fun w => (w.re - c.re)^2 + (w.im - c.im)^2 + |w.im| with hq
  have cq : Continuous q := by
    have := Complex.continuous_re
    have := Complex.continuous_im
    fun_prop
  have q0 : ∀ w, 0 ≤ q w := fun w => by positivity
  obtain ⟨K, hK⟩ : ∃ K, ∀ w ∈ closedBall c R, q w ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_closedBall c R).bddAbove_image cq.continuousOn
    exact ⟨K, fun w hw => hK ⟨w, hw, rfl⟩⟩
  have K0 : 0 ≤ K := (q0 w₀).trans (hK w₀ hw₀)
  obtain ⟨ε, hε, h7⟩ : ∃ ε, 0 < ε ∧ ε * K < h w₀ - f w₀ := by
    refine ⟨(h w₀ - f w₀) / (K+1), div_pos (by linarith) (by linarith), ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  set g : ℂ → ℝ := fun w => f w - h w - ε * q w with hg
  have cg : ContinuousOn g (closedBall c R) := (hf.sub hh).sub (continuousOn_const.mul cq.continuousOn)
  obtain ⟨w₁, hw₁, hmin⟩ := (isCompact_closedBall c R).exists_isMinOn ⟨w₀, hw₀⟩ cg
  have h8 : f w₁ - h w₁ - ε * q w₁ ≤ f w₀ - h w₀ - ε * q w₀ := hmin hw₀
  have h9 := mul_nonneg hε.le (q0 w₀)
  have h10 : w₁ ∈ ball c R := by
    refine mem_ball.2 ((mem_closedBall.1 hw₁).lt_of_ne fun h => ?_)
    have a1 := h4 w₁ (mem_sphere.2 h)
    have a2 := mul_le_mul_of_nonneg_left (hK w₁ hw₁) hε.le
    linarith
  by_cases him : w₁.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, w₁ = (x : ℂ) := ⟨w₁.re, Complex.ext rfl (by simpa using him)⟩
    obtain ⟨ρ, hρ, h11⟩ := Metric.isOpen_iff.1 isOpen_ball _ h10
    obtain ⟨P, M, hPM, hP, hM⟩ := h3 x h10
    have h12 := jump_min (a := c.im) (ε := ε) hP hM (h1 x h10) hρ fun y hy => by
      have b1 : pt x y ∈ closedBall c R := ball_subset_closedBall (h11 (by
        rw [mem_ball, dist_eq_norm, show pt x y - (x : ℂ) = y * Complex.I by unfold pt; ring, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real]
        exact hy))
      have b2 : f x - h x - ε * q x ≤ f (pt x y) - h (pt x y) - ε * q (pt x y) := hmin b1
      simp only [hq, pt_re, pt_im, Complex.ofReal_re, Complex.ofReal_im, abs_zero] at b2
      rw [pt_zero]
      linarith
    linarith
  · set G : ℂ → ℝ := fun w => f w - h w - ε * (|w.im| +
      (2 * (w₁.re - c.re) * (w.re - w₁.re) + 2 * (w₁.im - c.im) * (w.im - w₁.im) + ((w₁.re - c.re)^2 + (w₁.im - c.im)^2))) with hG
    have e1 : ∀ w, G w = g w + ε * ((w.re - w₁.re)^2 + (w.im - w₁.im)^2) := fun w => by simp only [hG, hg, hq]; ring
    have o1 : ∀ᶠ w in 𝓝 w₁, w ∈ ball c R ∧ w.im ≠ 0 := by
      filter_upwards [isOpen_ball.mem_nhds h10, (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds him] with w a b
      exact ⟨a, b⟩
    obtain ⟨σ, hσ, h11⟩ := Metric.eventually_nhds_iff.1 o1
    have s1 : |σ/2| = σ/2 := abs_of_pos (by linarith)
    have hH : HarmonicOnNhd G (closedBall w₁ |σ/2|) := fun w hw => by
      have hw' : dist w w₁ < σ := by rw [s1] at hw; linarith [mem_closedBall.1 hw]
      obtain ⟨b1, b2⟩ := h11 hw'
      have r1 : HarmonicAt (fun w : ℂ => w.re) w := analyticAt_id.harmonicAt_re
      have r2 : HarmonicAt (fun w : ℂ => w.im) w := analyticAt_id.harmonicAt_im
      have r3 := ((((r1.sub (harmonicAt_const w₁.re)).const_smul (c := 2 * (w₁.re - c.re))).add
        ((r2.sub (harmonicAt_const w₁.im)).const_smul (c := 2 * (w₁.im - c.im)))).add
          (harmonicAt_const ((w₁.re - c.re)^2 + (w₁.im - c.im)^2)))
      exact ((h2 w b1 b2).sub (h1 w b1)).sub (((abs_im_harm b2).add r3).const_smul (c := ε))
    have m1 := hH.circleAverage_eq
    have hc : ContinuousOn G (sphere w₁ |σ/2|) := (hH.continuousOn).mono sphere_subset_closedBall
    have m2 : Real.circleAverage (fun _ : ℂ => G w₁ + ε * (σ/2)^2) w₁ (σ/2) ≤ Real.circleAverage G w₁ (σ/2) := by
      refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hc.circleIntegrable' fun w hw => ?_
      have b0 : dist w w₁ = σ/2 := by rw [s1] at hw; exact mem_sphere.1 hw
      obtain ⟨b1, -⟩ := h11 (show dist w w₁ < σ by linarith)
      have b2 : g w₁ ≤ g w := hmin (ball_subset_closedBall b1)
      have b3 : (w.re - w₁.re)^2 + (w.im - w₁.im)^2 = (σ/2)^2 := by
        rw [← b0, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
      rw [e1, e1, b3]
      simp only [sub_self]
      linarith
    rw [Real.circleAverage_const, m1] at m2
    nlinarith [mul_pos hε (pow_pos (show 0 < σ/2 by linarith) 2)]

/-- f is continuous and superharmonic near the real point x₀: in one disc around x₀ it lies above each function that is harmonic
in a smaller disc, continuous on the closed disc and not larger than f on the circle. -/
def SuperAt (f : ℂ → ℝ) (x₀ : ℝ) : Prop :=
  (∀ᶠ w in 𝓝 (x₀ : ℂ), ContinuousAt f w) ∧ ∃ δ, 0 < δ ∧ ∀ (c : ℂ) (R : ℝ), closedBall c R ⊆ ball (x₀ : ℂ) δ →
    ∀ h : ℂ → ℝ, ContinuousOn h (closedBall c R) → HarmonicOnNhd h (ball c R) → (∀ w ∈ sphere c R, h w ≤ f w) →
      ∀ w ∈ closedBall c R, h w ≤ f w

/-- Superharmonicity from the jumps P - M ≤ 0 near x₀. -/
theorem Corner.super {P M : ℝ} (hc : Corner f x₀ P M) (hj : ∀ᶠ x : ℝ in 𝓝 x₀, ∃ P M : ℝ, Corner f x P M ∧ P ≤ M) :
    SuperAt f x₀ := by
  have hj' : ∀ᶠ w : ℂ in 𝓝 (x₀ : ℂ), ∃ P M : ℝ, Corner f w.re P M ∧ P ≤ M :=
    (Complex.continuous_re.tendsto (x₀ : ℂ)).eventually (by simpa using hj)
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (hc.cont.and (hc.harm.and hj'))
  refine ⟨hc.cont, δ, hδ, fun c R hs h k1 k2 k3 => super_of_jump (fun w hw => (h1 (hs hw)).1.continuousWithinAt)
    (fun w hw => (h1 (hs (ball_subset_closedBall hw))).2.1) (fun x hx => ?_) k1 k2 k3⟩
  obtain ⟨P, M, c1, c2⟩ := (h1 (hs (ball_subset_closedBall hx))).2.2
  exact ⟨P, M, c2, c1.up, c1.down⟩

/-- **The minimum principle** (13b_precision.tex:166): the minimum of f cannot be zero at x₀ if f > 0 for small y ≠ 0. -/
theorem SuperAt.pos (hs : SuperAt f x₀) (hp : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < f w) : 0 < f x₀ := by
  obtain ⟨hc, δ, hδ, h1⟩ := hs
  obtain ⟨σ, hσ, h2⟩ := Metric.eventually_nhds_iff.1 (hc.and hp)
  obtain ⟨ρ, hρ, r1, r2⟩ : ∃ ρ, 0 < ρ ∧ ρ < δ ∧ ρ < σ :=
    ⟨min δ σ / 2, by positivity, by linarith [min_le_left δ σ, lt_min hδ hσ], by linarith [min_le_right δ σ, lt_min hδ hσ]⟩
  have cf : ContinuousOn f (closedBall (x₀ : ℂ) ρ) := fun w hw => (h2 ((mem_closedBall.1 hw).trans_lt r2)).1.continuousWithinAt
  -- f ≥ 0 on the circle, also at its two real points
  have f0 : ∀ w ∈ sphere (x₀ : ℂ) ρ, 0 ≤ f w := fun w hw => by
    have hw' : dist w (x₀ : ℂ) < σ := by rw [mem_sphere.1 hw]; exact r2
    by_cases him : w.im = 0
    · have hw1 : w = pt w.re 0 := by rw [pt_zero]; exact Complex.ext rfl (by simpa using him)
      have t1 : Tendsto (fun y : ℝ => pt w.re y) (𝓝 0) (𝓝 w) := by
        have := pt_tendsto w.re
        rwa [← pt_zero, ← hw1] at this
      have t2 : Tendsto (fun y : ℝ => f (pt w.re y)) (𝓝[>] 0) (𝓝 (f w)) :=
        ((h2 hw').1.tendsto.comp t1).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto t2 ?_
      have t3 : ∀ᶠ y : ℝ in 𝓝[>] 0, dist (pt w.re y) (x₀ : ℂ) < σ :=
        (t1.eventually (isOpen_ball.mem_nhds (mem_ball.2 hw'))).filter_mono nhdsWithin_le_nhds
      filter_upwards [t3, self_mem_nhdsWithin] with y y1 y2
      exact ((h2 y1).2 (by rw [pt_im]; exact ne_of_gt y2)).le
    · exact ((h2 hw').2 him).le
  -- f ≥ m > 0 on the part |Im w| ≥ ρ/2 of the circle
  obtain ⟨m, hm, hmS⟩ : ∃ m, 0 < m ∧ ∀ w ∈ sphere (x₀ : ℂ) ρ, ρ/2 ≤ |w.im| → m ≤ f w := by
    have hS : IsCompact (sphere (x₀ : ℂ) ρ ∩ {w : ℂ | ρ/2 ≤ |w.im|}) :=
      (isCompact_sphere _ _).inter_right (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_im))
    have hne : (sphere (x₀ : ℂ) ρ ∩ {w : ℂ | ρ/2 ≤ |w.im|}).Nonempty := by
      refine ⟨pt x₀ ρ, ?_, ?_⟩
      · rw [mem_sphere, dist_eq_norm, show pt x₀ ρ - (x₀ : ℂ) = ρ * Complex.I by unfold pt; ring, norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      · show ρ/2 ≤ |(pt x₀ ρ).im|
        rw [pt_im, abs_of_pos hρ]; linarith
    obtain ⟨w₁, hw₁, hmin⟩ := hS.exists_isMinOn hne (cf.mono (inter_subset_left.trans sphere_subset_closedBall))
    refine ⟨f w₁, (h2 (by rw [mem_sphere.1 hw₁.1]; exact r2)).2 fun h0 => ?_, fun w hw hw' => hmin ⟨hw, hw'⟩⟩
    have h3 : ρ/2 ≤ |w₁.im| := hw₁.2
    rw [h0, abs_zero] at h3
    linarith
  -- the harmonic function (m/2)(1/2 - Re (w-x₀)²/ρ²)
  set h : ℂ → ℝ := fun w => m/2 * (1/2 - (((w - x₀)^2).re) / ρ^2) with hh
  have h3 := h1 (x₀ : ℂ) ρ (closedBall_subset_ball r1) h (by
      have := Complex.continuous_re
      exact Continuous.continuousOn (by fun_prop)) (fun w _ => by
      have a1 : HarmonicAt (fun w : ℂ => ((w - x₀)^2).re) w := AnalyticAt.harmonicAt_re (by fun_prop)
      have a2 := (((harmonicAt_const (1/2 : ℝ)).sub (a1.const_smul (c := (ρ^2)⁻¹))).const_smul (c := m/2))
      refine (harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).2 a2
      simp only [hh, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring) (fun w hw => by
      have b1 : (w.re - x₀)^2 + w.im^2 = ρ^2 := by
        rw [← mem_sphere.1 hw, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have b2 : h w = m/2 * (2 * (w.im^2 / ρ^2) - 1/2) := by
        have b3 : ((w - x₀)^2).re = ρ^2 - 2 * w.im^2 := by
          rw [← b1, sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        simp only [hh]
        rw [b3]
        field_simp
        ring
      have b4 : w.im^2 / ρ^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (w.re - x₀)]
      rw [b2]
      rcases le_total (ρ/2) |w.im| with b5 | b5
      · nlinarith [hmS w hw b5]
      · have b6 : w.im^2 / ρ^2 ≤ 1/4 := by
          rw [div_le_iff₀ (by positivity), ← sq_abs]
          nlinarith [abs_nonneg w.im]
        nlinarith [f0 w hw]) (x₀ : ℂ) (mem_closedBall_self hρ.le)
  have h4 : h (x₀ : ℂ) = m/4 := by simp only [hh, sub_self]; norm_num; ring
  rw [h4] at h3
  linarith
end General

section Axis
open Axis (Cyl lineHeights circHeights VL VC Chars Heights target)
open scoped LogQuad
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {𝓜 : Model X μ} {Γ : Chars X μ} {h : Heights 𝓜 Γ} {H T : ℕ → X → ℝ} {V : X → ℝ → ℝ} {c : ℝ → X}

/-- B is superharmonic across the tie of the heights ±jt and ±(j+2)t. -/
theorem TieData.super (D : TieData h H T V c) (j : ℕ) {x₀ : ℝ} (hx : ∀ᶠ x in 𝓝 x₀, j = 0 → c x ≠ 0) :
    SuperAt (tieB h V c j) x₀ := by
  have key : ∀ x : ℝ, (j = 0 → c x ≠ 0) → ∃ P M : ℝ, Corner (tieB h V c j) x P M ∧ P ≤ M := fun x hx => by
    obtain ⟨p, m, h1, h2⟩ := D.tie_jump j hx
    refine ⟨p, m, h1, ?_⟩
    have h3 := D.H_pos (j+1) (c x)
    have h4 : (p - m) / (2*π) ≤ 0 := by
      rw [h2]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [ite_eq_left rfl]; linarith
      · rw [ite_eq_right hj.ne']
        obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
        have h5 := D.H_pos n (c x)
        linarith
    have := (div_le_iff₀ (by positivity : 0 < 2*π)).1 h4
    linarith
  obtain ⟨P, M, h1, -⟩ := key x₀ hx.self_of_nhds
  exact h1.super (hx.mono key)

/-- **B is superharmonic across each tie**, Δ = 1 (13b_precision.tex:163-166). -/
theorem super_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) {V : ℝ → ℝ → ℝ}
    (hV : V = VL (target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))
    (j : ℕ) {x₀ : ℝ} (hx : j = 0 → x₀ ≠ 0) : SuperAt (tieL V j) x₀ := by
  rw [← tieB_line]
  refine (tieData_line hl hT hV).super j ?_
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · filter_upwards [isOpen_ne.mem_nhds (hx h0)] with x h1 _ using h1
  · exact Eventually.of_forall fun x h1 => absurd h1 h0.ne'

/-- B > 0 at the tie by the superharmonicity of B, Δ = 1. -/
theorem tieL_pos {b z : ℝ} {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) {V : ℝ → ℝ → ℝ}
    (hV : V = VL (target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))
    (j : ℕ) {x₀ : ℝ} (hx : j = 0 → x₀ ≠ 0) : 0 < tieL V j x₀ :=
  (super_isotropic hl hT hV j hx).pos (tieL_germ hl hT hV x₀ j)

/-- **B is superharmonic across each tie**, Δ > 1 (13b_precision.tex:163-166). -/
theorem super_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {V : Circ → ℝ → ℝ} {t : ℝ}
    (ht : t = Real.arcosh Δ) (hV : V = VC (target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl)))
    (j : ℕ) {x₀ : ℝ} (hx : j = 0 → (x₀ : Circ) ≠ 0) : SuperAt (tieC t V j) x₀ := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  refine D.super j ?_
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · filter_upwards [(isOpen_ne.preimage D.cover).mem_nhds (hx h0)] with x h1 _ using h1
  · exact Eventually.of_forall fun x h1 => absurd h1 h0.ne'

/-- B > 0 at the tie by the superharmonicity of B, Δ > 1. -/
theorem tieC_pos {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {V : Circ → ℝ → ℝ} {t : ℝ}
    (ht : t = Real.arcosh Δ) (hV : V = VC (target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl)))
    (j : ℕ) {x₀ : ℝ} (hx : j = 0 → (x₀ : Circ) ≠ 0) : 0 < tieC t V j x₀ :=
  (super_easyAxis hΔ hl hT ht hV j hx).pos (tieC_germ hΔ hl hT ht hV x₀ j)
end Axis

section Plane
open Lim Seg Plane Ang Ang.Tie Har
open Axis (Cyl VC mC)

/-- **B is superharmonic across each tie** r+1 ≤ Λ, Δ = cos πα (13b_precision.tex:163-166), in the situation of `tie_pos`. -/
theorem super_plane {α : ℝ} {Λ : ℕ∞} (hL : IsLen α Λ) (b z : ℝ) {μ : Measure Cyl} (hμ : μ.map reflCyl = μ)
    (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r) {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ}
    (hD : DV α μ U G n D) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hn : (row α r).u + 2 * (row α r).v ≤ n) (hU : offG α r ∈ U) {x₀ : ℝ}
    (hx : x₀ ≠ 0) : SuperAt (tieW α D r) x₀ := by
  have key : ∀ x : ℝ, x ≠ 0 → ∃ P M : ℝ, Corner (tieW α D r) x P M ∧ P ≤ M := fun x hx => by
    obtain ⟨P, M, c, h1, h2⟩ := tie_jump hL b z hμ hR hD h hn hU hx
    have hu : (if r = 0 then 0 else rhoE Λ α b z r x - TE α b z r x) ≤ 0 := by
      split_ifs with h0
      · exact le_rfl
      · linarith [rho_lt hL b z (show 1 ≤ r by omega) (lt_of_succ h).le x]
    refine ⟨P, M, c, ?_⟩
    have hj : (P - M) / (2*π) ≤ 0 := by
      rcases h.lt_or_eq with h3 | h3
      · obtain ⟨s, hs⟩ := run_exists hL (Nat.le_add_left 1 r) h3
        rw [h2 s hs]
        linarith [dZ_le hL b z (Nat.le_add_left 1 r) hs x]
      · rw [h1 h3]; exact hu
    have := (div_le_iff₀ (by positivity : 0 < 2*π)).1 hj
    linarith
  obtain ⟨P, M, h1, -⟩ := key x₀ hx
  exact h1.super (by filter_upwards [isOpen_ne.mem_nhds hx] with x h2 using key x h2)

/-- B > 0 at the tie by the superharmonicity of B, Δ = cos πα, z ≤ 0, for every measure with the rows (5.3) at (b,z). -/
theorem tieW_pos {α : ℝ} {Λ : ℕ∞} (hL : IsLen α Λ) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hμ : μ.map reflCyl = μ) (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r) {U : ℕ → Set ℝ} {G : ℝ → ℝ → Prop}
    {D : ℝ → ℕ → ℝ → ℝ} (hD : ∀ n, DV α μ (U n) G n D) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ)
    (hU : offG α r ∈ U ((row α r).u + 2 * (row α r).v)) {x₀ : ℝ} (hx : x₀ ≠ 0) : 0 < tieW α D r x₀ :=
  (super_plane hL b z hμ hR (hD _) h le_rfl hU hx).pos (tieW_germ hL b z0 hμ hR hD hx h hU)
end Plane

#print axioms super_of_jump
#print axioms Corner.super
#print axioms SuperAt.pos
#print axioms super_isotropic
#print axioms super_easyAxis
#print axioms super_plane
#print axioms tieL_pos
#print axioms tieC_pos
#print axioms tieW_pos
end XXZ.AnnalsGibbs.TBA.Original
