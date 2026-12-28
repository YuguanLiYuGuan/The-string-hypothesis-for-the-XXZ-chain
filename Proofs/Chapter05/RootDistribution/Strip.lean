import Original56.Green

/-!
The distributional Laplacian of the difference of a potential at two heights (10_axisroots.tex:143-161, 13_matching.tex:31-38).

`Kink r f h`: f is continuous on |Im w| < r, harmonic off the real line, and the jump of ∂_yf at the real line is 2πh.
`Source V Λ`: ΔV = 2πΛ in the sense of distributions.  `strip_core`: if ΔV₁ = 2πm₁, ΔV₂ = 2πm₂ and
V₁(x, v₁+y) - V₂(x, v₂+y) = f(x+iy) almost everywhere for |y| < r, then the translates of m₁ by -v₁ and of m₂ by -v₂ differ, on
test functions a(x)η(y) with η supported in (-r, r), by η(0) ∫ a h dx.  With V₁ = V₂ this is a statement on two heights of one
potential, with V₂ = 0 a statement on one height.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim (lap)

/-- f is continuous on the strip |Im w| < r and harmonic there off the real line; the normal derivative ∂_yf is bounded on bounded
sets and has one-sided limits at the real line, and its jump is 2πh(x). -/
structure Kink (r : ℝ) (f : ℂ → ℝ) (h : ℝ → ℝ) : Prop where
  cont : ContinuousOn f {w | |w.im| < r}
  harm : HarmonicOnNhd f {w | |w.im| < r ∧ w.im ≠ 0}
  bdd : ∀ R ρ : ℝ, ρ < r → ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ R → |w.im| ≤ ρ → w.im ≠ 0 → |dir f Complex.I w| ≤ C
  jump : ∃ P M : ℝ → ℝ, (∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) (𝓝[>] 0) (𝓝 (P x))) ∧
    (∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) (𝓝[<] 0) (𝓝 (M x))) ∧ ∀ x, P x - M x = 2 * π * h x

/-- The one-sided limits of the normal derivative are locally bounded and measurable. -/
theorem lim_int {f : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hh : HarmonicOnNhd f {w | |w.im| < r ∧ w.im ≠ 0})
    (hb : ∀ R ρ : ℝ, ρ < r → ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ R → |w.im| ≤ ρ → w.im ≠ 0 → |dir f Complex.I w| ≤ C) {l : Filter ℝ}
    [l.NeBot] [l.IsCountablyGenerated] (hl : ∀ᶠ y in l, |y| ≤ r / 2 ∧ y ≠ 0) {L : ℝ → ℝ}
    (hL : ∀ x, Tendsto (fun y => dir f Complex.I (pt x y)) l (𝓝 (L x))) {a : ℝ → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) : Integrable fun x => L x * a x := by
  obtain ⟨R, hR⟩ := hac.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨C, hC⟩ := hb R (r/2) (by linarith)
  have hslice : ∀ᶠ y in l, Continuous fun x => dir f Complex.I (pt x y) := by
    filter_upwards [hl] with y hy
    rw [← continuousOn_univ]
    exact (dir_analytic (harm_analytic hh) Complex.I).continuousOn.comp
      (pt_cont.comp (by fun_prop : Continuous fun x : ℝ => (x, y))).continuousOn
      fun x _ => ⟨by rw [pt_im]; linarith [hy.1], by rw [pt_im]; exact hy.2⟩
  have hm : AEStronglyMeasurable L := by
    obtain ⟨y, hy⟩ := exists_seq_tendsto l
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hy.eventually hslice)
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun n x => dir f Complex.I (pt x (y (n + N))))
      (fun n => (hN _ (Nat.le_add_left _ _)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    exact ((hL x).comp hy).comp (tendsto_add_atTop_nat N)
  refine Integrable.mono' ((ha.abs).integrable_of_hasCompactSupport hac.abs |>.const_mul C) (hm.mul ha.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hx : x ∈ tsupport a
  · refine mul_le_mul_of_nonneg_right (le_of_tendsto (hL x).abs ?_) (abs_nonneg _)
    filter_upwards [hl] with y hy
    refine hC _ ?_ (by rw [pt_im]; exact hy.1) (by rw [pt_im]; exact hy.2)
    rw [pt_re]; simpa using hR hx
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Green's identity for a function with a kink: ∫∫ f Δ(aη) = 2πη(0) ∫ h a dx. -/
theorem Kink.green {r : ℝ} {f : ℂ → ℝ} {h : ℝ → ℝ} (K : Kink r f h) (hr : 0 < r) {a η : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hac : HasCompactSupport a) (hη : ContDiff ℝ 2 η) (hs : ∃ ρ < r, ∀ y, ρ < |y| → η y = 0) :
    ∫ q : ℝ × ℝ, f (pt q.1 q.2) * (deriv (deriv a) q.1 * η q.2 + a q.1 * deriv (deriv η) q.2) =
      2 * π * (η 0 * ∫ x, h x * a x) := by
  obtain ⟨P, M, hP, hM, hj⟩ := K.jump
  obtain ⟨ρ, hρ, hρ0⟩ := hs
  have hr2 : 0 < r / 2 := by linarith
  rw [Original.green K.cont K.harm K.bdd hP hM ha hac hη (ρ := max ρ (r/2)) (lt_max_of_lt_right hr2) (max_lt hρ (by linarith))
    fun y hy => hρ0 y ((le_max_left _ _).trans_lt hy)]
  have hl : ∀ᶠ y : ℝ in 𝓝 0, |y| ≤ r / 2 := by
    have h1 : ∀ᶠ y : ℝ in 𝓝 0, |y| < r / 2 := (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hr2)
    filter_upwards [h1] with y hy using hy.le
  have iP := lim_int hr K.harm K.bdd (l := 𝓝[>] 0) (by
    filter_upwards [nhdsWithin_le_nhds hl, self_mem_nhdsWithin] with y h1 h2 using ⟨h1, (mem_Ioi.1 h2).ne'⟩) hP ha.continuous hac
  have iM := lim_int hr K.harm K.bdd (l := 𝓝[<] 0) (by
    filter_upwards [nhdsWithin_le_nhds hl, self_mem_nhdsWithin] with y h1 h2 using ⟨h1, (mem_Iio.1 h2).ne⟩) hM ha.continuous hac
  rw [← integral_sub iP iM, mul_left_comm (2 * π), ← integral_const_mul (2 * π) fun x => h x * a x]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show P x * a x - M x * a x = 2 * π * (h x * a x)
  rw [← sub_mul, hj]; ring

/-- The Laplacian of a(x)η(v). -/
theorem lap_prod {a η : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hη : ContDiff ℝ 2 η) (q : ℝ × ℝ) :
    lap (fun q => a q.1 * η q.2) q = deriv (deriv a) q.1 * η q.2 + a q.1 * deriv (deriv η) q.2 := by
  have pd : ∀ {b θ : ℝ → ℝ}, Differentiable ℝ b → Differentiable ℝ θ → ∀ q : ℝ × ℝ,
      fderiv ℝ (fun q : ℝ × ℝ => b q.1 * θ q.2) q (1, 0) = deriv b q.1 * θ q.2 ∧
      fderiv ℝ (fun q : ℝ × ℝ => b q.1 * θ q.2) q (0, 1) = b q.1 * deriv θ q.2 := fun {b θ} hb hθ q => by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => b q.1) (deriv b q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (hb q.1).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => θ q.2) (deriv θ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (hθ q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd
    have h3 : HasFDerivAt (fun q : ℝ × ℝ => b q.1 * θ q.2) _ q := h1.mul h2
    rw [h3.fderiv]
    constructor <;> simp [mul_comm]
  have ha1 : ContDiff ℝ 1 (deriv a) := ((contDiff_succ_iff_deriv (n := 1)).1 ha).2.2
  have hη1 : ContDiff ℝ 1 (deriv η) := ((contDiff_succ_iff_deriv (n := 1)).1 hη).2.2
  have da := ha.differentiable two_ne_zero
  have dη := hη.differentiable two_ne_zero
  unfold lap
  rw [show (fun q => fderiv ℝ (fun q : ℝ × ℝ => a q.1 * η q.2) q (1, 0)) = fun q => deriv a q.1 * η q.2 from
      funext fun q => (pd da dη q).1, show (fun q => fderiv ℝ (fun q : ℝ × ℝ => a q.1 * η q.2) q (0, 1)) =
      fun q => a q.1 * deriv η q.2 from funext fun q => (pd da dη q).2, (pd (ha1.differentiable one_ne_zero) dη q).1,
    (pd da (hη1.differentiable one_ne_zero) q).2]

theorem prod_supp {a η : ℝ → ℝ} (hac : HasCompactSupport a) (hηc : HasCompactSupport η) :
    HasCompactSupport fun q : ℝ × ℝ => a q.1 * η q.2 :=
  HasCompactSupport.intro (hac.isCompact.prod hηc.isCompact) fun q hq => by
    rw [mem_prod, not_and_or] at hq
    rcases hq with h | h
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

theorem supp_of_far {η : ℝ → ℝ} {ρ : ℝ} (hs : ∀ y, ρ < |y| → η y = 0) : HasCompactSupport η :=
  HasCompactSupport.intro (isCompact_Icc (a := -ρ) (b := ρ)) fun y hy => hs y (by
    by_contra h; exact hy (abs_le.1 (not_lt.1 h)))

/-- ΔV = 2πΛ in the sense of distributions. -/
structure Source (V : ℝ × ℝ → ℝ) (Λ : (ℝ × ℝ → ℝ) → ℝ) : Prop where
  int : ∀ φ : ℝ × ℝ → ℝ, Continuous φ → HasCompactSupport φ → Integrable fun q => V q * φ q
  lap : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 2 g → HasCompactSupport g → ∫ q, V q * lap g q = 2 * π * Λ g

/-- **The distributional Laplacian of V₁(x, v₁+y) - V₂(x, v₂+y)** on test functions a(x)η(y), where ΔVᵢ = 2πΛᵢ and the difference
is almost everywhere a function with a kink of size 2πh. -/
theorem strip_core {V₁ V₂ : ℝ × ℝ → ℝ} {Λ₁ Λ₂ : (ℝ × ℝ → ℝ) → ℝ} (S₁ : Source V₁ Λ₁) (S₂ : Source V₂ Λ₂) {r v₁ v₂ : ℝ}
    (hr : 0 < r) {f : ℂ → ℝ} {h : ℝ → ℝ} (K : Kink r f h)
    (hV : ∀ᵐ q : ℝ × ℝ, |q.2| < r → V₁ (q.1, v₁ + q.2) - V₂ (q.1, v₂ + q.2) = f (pt q.1 q.2)) {a η : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hac : HasCompactSupport a) (hη : ContDiff ℝ 2 η) (hs : ∃ ρ < r, ∀ y, ρ < |y| → η y = 0) :
    Λ₁ (fun q => a q.1 * η (q.2 - v₁)) = Λ₂ (fun q => a q.1 * η (q.2 - v₂)) + η 0 * ∫ x, h x * a x := by
  obtain ⟨ρ, hρ, hρ0⟩ := hs
  have hηc := supp_of_far hρ0
  set φ : ℝ × ℝ → ℝ := fun q => deriv (deriv a) q.1 * η q.2 + a q.1 * deriv (deriv η) q.2 with hφ
  have ha1 : ContDiff ℝ 1 (deriv a) := ((contDiff_succ_iff_deriv (n := 1)).1 ha).2.2
  have hη1 : ContDiff ℝ 1 (deriv η) := ((contDiff_succ_iff_deriv (n := 1)).1 hη).2.2
  have cφ : Continuous φ :=
    (((ha1.continuous_deriv le_rfl).comp continuous_fst).mul (hη.continuous.comp continuous_snd)).add
      ((ha.continuous.comp continuous_fst).mul ((hη1.continuous_deriv le_rfl).comp continuous_snd))
  have sφ : HasCompactSupport φ := (prod_supp hac.deriv.deriv hηc).add (prod_supp hac hηc.deriv.deriv)
  have shift : ∀ {V : ℝ × ℝ → ℝ} {Λ : (ℝ × ℝ → ℝ) → ℝ}, Source V Λ → ∀ v : ℝ,
      Integrable (fun q : ℝ × ℝ => V (q.1, v + q.2) * φ q) ∧
      ∫ q : ℝ × ℝ, V (q.1, v + q.2) * φ q = 2 * π * Λ fun q => a q.1 * η (q.2 - v) := fun {V Λ} S v => by
    have sη : ContDiff ℝ 2 fun u => η (u - v) := hη.comp (contDiff_id.sub contDiff_const)
    have cη : HasCompactSupport fun u => η (u - v) := hηc.comp_homeomorph (Homeomorph.subRight v)
    have sg : ContDiff ℝ 2 fun q : ℝ × ℝ => a q.1 * η (q.2 - v) := (ha.comp contDiff_fst).mul (sη.comp contDiff_snd)
    have cg : HasCompactSupport fun q : ℝ × ℝ => a q.1 * η (q.2 - v) := prod_supp hac cη
    have e : ∀ q : ℝ × ℝ, lap (fun q : ℝ × ℝ => a q.1 * η (q.2 - v)) (q + (0, v)) = φ q := fun q => by
      have := lap_prod ha sη (q + (0, v))
      rw [this]
      have d1 : deriv (fun u => η (u - v)) = fun u => deriv η (u - v) := funext fun u => deriv_comp_sub_const _ _ _
      rw [d1, deriv_comp_sub_const]
      simp [hφ]
    have el : (lap fun q : ℝ × ℝ => a q.1 * η (q.2 - v)) = fun q => φ (q - (0, v)) := funext fun q => by
      rw [← e, sub_add_cancel]
    have ct : Continuous (lap fun q : ℝ × ℝ => a q.1 * η (q.2 - v)) := by
      rw [el]; exact cφ.comp (continuous_id.sub continuous_const)
    have cc : HasCompactSupport (lap fun q : ℝ × ℝ => a q.1 * η (q.2 - v)) := by
      rw [el]; exact sφ.comp_homeomorph (Homeomorph.subRight ((0:ℝ), v))
    have i1 := S.int _ ct cc
    have i2 := i1.comp_add_right ((0:ℝ), v)
    have hp : ∀ q : ℝ × ℝ, V (q + (0, v)) * lap (fun q : ℝ × ℝ => a q.1 * η (q.2 - v)) (q + (0, v)) = V (q.1, v + q.2) * φ q :=
      fun q => by rw [e]; congr 2; ext <;> simp [add_comm]
    refine ⟨i2.congr (ae_of_all _ hp), ?_⟩
    rw [← S.lap _ sg cg, ← integral_add_right_eq_self (fun q => V q * lap (fun q : ℝ × ℝ => a q.1 * η (q.2 - v)) q) ((0:ℝ), v)]
    exact integral_congr_ae (ae_of_all _ fun q => (hp q).symm)
  have key : ∫ q : ℝ × ℝ, f (pt q.1 q.2) * φ q =
      2 * π * (Λ₁ (fun q => a q.1 * η (q.2 - v₁)) - Λ₂ fun q => a q.1 * η (q.2 - v₂)) := by
    rw [mul_sub, ← (shift S₁ v₁).2, ← (shift S₂ v₂).2, ← integral_sub (shift S₁ v₁).1 (shift S₂ v₂).1]
    refine integral_congr_ae ?_
    filter_upwards [hV] with q hq
    rw [← sub_mul]
    rcases lt_or_ge (|q.2|) r with h1 | h1
    · rw [hq h1]
    · have h2 : φ q = 0 := by
        have hfar : IsOpen {y : ℝ | ρ < |y|} := isOpen_lt continuous_const continuous_abs
        have zd : ∀ {g : ℝ → ℝ}, (∀ y, ρ < |y| → g y = 0) → ∀ y, ρ < |y| → deriv g y = 0 := fun {g} hg y hy => by
          have : g =ᶠ[𝓝 y] fun _ => 0 := by filter_upwards [hfar.mem_nhds hy] with u hu using hg u hu
          rw [this.deriv_eq, deriv_const]
        have h3 := hρ.trans_le h1
        simp only [hφ]; rw [hρ0 _ h3, zd (zd hρ0) _ h3]; ring
      rw [h2, mul_zero, mul_zero]
  have hG : ∫ q : ℝ × ℝ, f (pt q.1 q.2) * φ q = 2 * π * (η 0 * ∫ x, h x * a x) := K.green hr ha hac hη ⟨ρ, hρ, hρ0⟩
  have h2π : (2 * π) ≠ 0 := by positivity
  have := mul_left_cancel₀ h2π (key.symm.trans hG)
  linarith

#print axioms strip_core

end XXZ.AnnalsGibbs.TBA.Original
