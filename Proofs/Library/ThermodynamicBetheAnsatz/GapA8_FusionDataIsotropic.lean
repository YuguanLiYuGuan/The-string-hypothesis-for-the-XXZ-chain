import AnnalsGibbs.ClaudeTBAGapA7
import AnnalsGibbs.ClaudeTBATayA
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax

/-!
The common neighbourhood in Section 4.2 for Δ ≥ 1 (07_thermal.tex:10-33).

`ChainData` lists what the finite chain gives for finitely many pairs with displacements λ in a ball: 𝒯_1 of (3.20), the fusion
relation (3.21) with v = 1, the entire quotients (3.22), the values (3.23) at λ = 0, holomorphy in λ, joint continuity in (λ, x),
and the upper bound |𝒯_D(x; λ)| ≤ χ_D (C' U_D)^n for |Im x| ≤ t with n = 2 Σ (d - 1).  Here U_D = D + |Re x| on the line and
U_D = e^{Dt/2} on the circle.

From these facts the ratios 𝒯̃_D(x; λ)/𝒯̃_D(x; 0) lie within 1/2 of one for all D ≥ 1 and |Im x| ≤ t on a smaller neighbourhood of
λ = 0.  This is the field `near` of `FusionData`.  The steps are the lower bound of the product (3.23), Schwarz's lemma in λ, and
compactness for the finitely many levels at which factors are removed.  The reduced eigenvalues are holomorphic in λ at every x,
also at the zeros of the removed factors.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Column
open Raw

variable {ϕ : ℂ → ℂ} {ι : Type*} [Fintype ι] {k : ι → ℕ} {c : ι → ℝ}

/-- What the finite chain gives for the pairs ν of dimension k_ν + 1 and centre c_ν, for all displacements |λ| < ρ.  The field
`upper` is the first bound of 07_thermal.tex:26 with U_D(x) = W D x.  It is asked for every D ≥ 1; 07_thermal.tex:17-22 gives it
for each D. -/
structure ChainData (ϕ : ℂ → ℂ) (t z : ℝ) (k : ι → ℕ) (c : ι → ℝ) (W : ℕ → ℂ → ℝ) (ρ : ℝ)
    (T Tr : ℕ → (ι → ℂ) → ℂ → ℂ) : Prop where
  pos : 0 < ρ
  first : ∀ lam ∈ Metric.ball 0 ρ, ∀ y, T 1 lam y = remP ϕ (t * Complex.I) k c 1 lam y
  fusion : ∀ lam ∈ Metric.ball 0 ρ, ∀ D : ℕ, 2 ≤ D → ∀ y, T D lam (y + t * Complex.I) * T D lam (y - t * Complex.I) =
    T (D+1) lam y * T (D-1) lam y + T 1 lam (y + D * (t * Complex.I)) * T 1 lam (y - D * (t * Complex.I))
  reduced : ∀ lam ∈ Metric.ball 0 ρ, ∀ D, 1 ≤ D → ∀ y, T D lam y = Tr D lam y * remP ϕ (t * Complex.I) k c D lam y
  entire : ∀ lam ∈ Metric.ball 0 ρ, ∀ D, 1 ≤ D → Differentiable ℂ (Tr D lam)
  vacuum : ∀ D : ℕ, 1 ≤ D → ∀ y, T D 0 y = chi z D *
    ∏ ν, Qs ϕ (t * Complex.I) (k ν) (c ν - y + D * (t * Complex.I)) * Qs ϕ (t * Complex.I) (k ν) (c ν - y - D * (t * Complex.I))
  holo : ∀ D : ℕ, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => T D lam y) (Metric.ball 0 ρ)
  cont : ∀ D : ℕ, 1 ≤ D → ContinuousOn (fun p : (ι → ℂ) × ℂ => T D p.1 p.2) (Metric.ball 0 ρ ×ˢ univ)
  upper : ∃ C' : ℝ, ∀ D : ℕ, 1 ≤ D → ∀ lam ∈ Metric.ball 0 ρ, ∀ y : ℂ, |y.im| ≤ t →
    ‖T D lam y‖ ≤ chi z D * (C' * W D y) ^ (2 * ∑ ν, k ν)

/-! ### Schwarz's lemma -/

/-- A holomorphic function on the ball of radius ρ with f(0) = 1 and |f| ≤ M is within 1/2 of one for |λ| ≤ ρ/(2(M+1)). -/
theorem schwarz_near {f : (ι → ℂ) → ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (Metric.ball 0 ρ)) (h1 : f 0 = 1)
    (hM : ∀ lam ∈ Metric.ball (0 : ι → ℂ) ρ, ‖f lam‖ ≤ M) {lam : ι → ℂ} (hl : ‖lam‖ ≤ ρ / (2 * (M + 1))) : ‖f lam - 1‖ ≤ 1/2 := by
  have hM1 : 1 ≤ M := by have := hM 0 (Metric.mem_ball_self hρ); rwa [h1, norm_one] at this
  have hm : lam ∈ Metric.ball (0 : ι → ℂ) ρ := by
    rw [mem_ball_zero_iff]
    refine hl.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := M + 1) hd (fun x hx => ?_) hm
  · rw [h1, dist_eq_norm, dist_zero_right] at h
    refine h.trans ?_
    calc (M+1)/ρ * ‖lam‖ ≤ (M+1)/ρ * (ρ / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 1/2 := by field_simp
  · rw [Metric.mem_closedBall, dist_eq_norm, h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [hM x hx]

/-! ### The removed factors -/

theorem remP_cont {η : ℂ} (hd : Differentiable ℂ ϕ) (D : ℕ) : Continuous fun p : (ι → ℂ) × ℂ => remP ϕ η k c D p.1 p.2 := by
  have hc := hd.continuous
  unfold remP rem two Qs
  fun_prop

theorem remP_diff_lam {η : ℂ} (hd : Differentiable ℂ ϕ) (D : ℕ) (y : ℂ) :
    Differentiable ℂ fun lam : ι → ℂ => remP ϕ η k c D lam y := by
  classical
  have h1 : ∀ ν, Differentiable ℂ (rem ϕ η (k ν + 1) D (c ν - y)) := fun ν => by unfold rem two Qs; fun_prop
  have h2 : ∀ ν, Differentiable ℂ fun lam : ι → ℂ => rem ϕ η (k ν + 1) D (c ν - y) (lam ν) := fun ν =>
    (h1 ν).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) ν).differentiable
  unfold remP
  exact fun lam => (HasFDerivAt.finsetProd (u := Finset.univ) fun ν _ => (h2 ν lam).hasFDerivAt).differentiableAt

/-- Every point is the centre of a circle on which the removed factors have no zeros. -/
theorem circle_free {t : ℝ} (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (D : ℕ) (lam : ι → ℂ) (y₀ : ℂ) :
    ∃ r > 0, ∀ y ∈ Metric.sphere y₀ r, remP ϕ (t * Complex.I) k c D lam y ≠ 0 := by
  have h1 := punct (remP_diff (k := k) (c := c) (η := t * Complex.I) hd D lam)
    (by simpa using remP_up (t := t) (k := k) (c := c) hz D lam 0) y₀
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, h⟩ := h1
  refine ⟨ε/2, half_pos hε, fun y hy => h (by rw [Metric.mem_sphere.1 hy]; linarith) ?_⟩
  rintro rfl
  rw [Metric.mem_sphere, dist_self] at hy
  linarith

/-- No factors are removed for D ≥ d. -/
theorem remP_one {η : ℂ} {D : ℕ} (h : ∀ ν, k ν + 1 ≤ D) (lam : ι → ℂ) (y : ℂ) : remP ϕ η k c D lam y = 1 := by
  unfold remP rem two
  refine Finset.prod_eq_one fun ν _ => ?_
  rw [show k ν + 1 - D = 0 by have := h ν; omega, Qs_zero, Qs_zero, one_mul]

theorem Qs_far {t : ℝ} {u μ : ℂ} (h0 : 0 < |u.re|) (h : ‖μ‖ ≤ |u.re| / 2) (m : ℕ) :
    Qs phiR (t * Complex.I) m (u + μ) ≠ 0 ∧ ‖Qs phiR (t * Complex.I) m u‖ ≤ 2 ^ m * ‖Qs phiR (t * Complex.I) m (u + μ)‖ := by
  have key : ∀ i : ℕ, ‖phiR (u + ((m:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I))‖ ≤
      2 * ‖phiR (u + μ + ((m:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I))‖ ∧
      phiR (u + μ + ((m:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I)) ≠ 0 := fun i => by
    set v := u + ((m:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I)
    have e : u + μ + ((m:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I) = v + μ := by ring
    have h1 : v.re = u.re := by simp [v]
    have h2 : |u.re| ≤ ‖v‖ := by rw [← h1]; exact Complex.abs_re_le_norm v
    have h3 : ‖v‖ ≤ ‖v + μ‖ + ‖μ‖ := by
      have := norm_sub_le (v + μ) μ; rwa [add_sub_cancel_right] at this
    rw [e]
    unfold phiR
    rw [norm_div, norm_div, Complex.norm_two]
    exact ⟨by linarith, div_ne_zero (norm_pos_iff.1 (by linarith)) two_ne_zero⟩
  unfold Qs
  constructor
  · exact Finset.prod_ne_zero_iff.2 fun i _ => (key i).2
  · rw [norm_prod, norm_prod]
    calc _ ≤ ∏ i ∈ range m, 2 * ‖phiR (u + μ + ((m:ℂ) - 1 - 2 * (i:ℂ)) * (t * Complex.I))‖ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (key i).1
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- On the line the removed factors have no zeros for large |Re y|, and their moduli at λ and at 0 are comparable. -/
theorem remP_far {t ρ : ℝ} (hρ : 0 < ρ) {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : ∀ ν, ρ ≤ |c ν - y.re|) {lam : ι → ℂ}
    (hl : ‖lam‖ < ρ) : remP phiR (t * Complex.I) k c D lam y ≠ 0 ∧
      ‖remP phiR (t * Complex.I) k c D 0 y‖ ≤ 2 ^ (2 * ∑ ν, k ν) * ‖remP phiR (t * Complex.I) k c D lam y‖ := by
  have key : ∀ ν, rem phiR (t * Complex.I) (k ν + 1) D (c ν - y) (lam ν) ≠ 0 ∧
      ‖rem phiR (t * Complex.I) (k ν + 1) D (c ν - y) 0‖ ≤
        2 ^ (2 * k ν) * ‖rem phiR (t * Complex.I) (k ν + 1) D (c ν - y) (lam ν)‖ := fun ν => by
    have h1 : ‖lam ν‖ < ρ := (norm_le_pi_norm lam ν).trans_lt hl
    have h2 : ‖lam ν / 2‖ ≤ ρ / 2 := by rw [norm_div, Complex.norm_two]; linarith
    have r1 : ((c ν:ℂ) - y + (t * Complex.I + 0/2)).re = c ν - y.re := by simp
    have r2 : ((c ν:ℂ) - y - (t * Complex.I + 0/2)).re = c ν - y.re := by simp
    have p1 := Qs_far (t := t) (u := (c ν:ℂ) - y + (t * Complex.I + 0/2)) (μ := lam ν / 2) (by rw [r1]; linarith [hy ν])
      (by rw [r1]; linarith [hy ν]) (k ν + 1 - D)
    have p2 := Qs_far (t := t) (u := (c ν:ℂ) - y - (t * Complex.I + 0/2)) (μ := -(lam ν / 2)) (by rw [r2]; linarith [hy ν])
      (by rw [r2, norm_neg]; linarith [hy ν]) (k ν + 1 - D)
    rw [show (c ν:ℂ) - y + (t * Complex.I + 0/2) + lam ν / 2 = c ν - y + (t * Complex.I + lam ν / 2) by ring] at p1
    rw [show (c ν:ℂ) - y - (t * Complex.I + 0/2) + -(lam ν / 2) = c ν - y - (t * Complex.I + lam ν / 2) by ring] at p2
    unfold rem two
    refine ⟨mul_ne_zero p1.1 p2.1, ?_⟩
    rw [norm_mul, norm_mul]
    have h3 : (2:ℝ) ^ (k ν + 1 - D) * 2 ^ (k ν + 1 - D) ≤ 2 ^ (2 * k ν) := by
      rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
    calc _ ≤ (2 ^ (k ν + 1 - D) * ‖Qs phiR (t * Complex.I) (k ν + 1 - D) (c ν - y + (t * Complex.I + lam ν / 2))‖) *
          (2 ^ (k ν + 1 - D) * ‖Qs phiR (t * Complex.I) (k ν + 1 - D) (c ν - y - (t * Complex.I + lam ν / 2))‖) :=
          mul_le_mul p1.2 p2.2 (norm_nonneg _) (by positivity)
      _ = 2 ^ (k ν + 1 - D) * 2 ^ (k ν + 1 - D) *
          (‖Qs phiR (t * Complex.I) (k ν + 1 - D) (c ν - y + (t * Complex.I + lam ν / 2))‖ *
            ‖Qs phiR (t * Complex.I) (k ν + 1 - D) (c ν - y - (t * Complex.I + lam ν / 2))‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  unfold remP
  refine ⟨Finset.prod_ne_zero_iff.2 fun ν _ => (key ν).1, ?_⟩
  rw [norm_prod, norm_prod, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ν _ => (key ν).2

/-! ### The ratios of the reduced eigenvalues -/

namespace ChainData
variable {t z ρ : ℝ} {W : ℕ → ℂ → ℝ} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ} (H : ChainData ϕ t z k c W ρ T Tr)
  (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0)
include H

theorem mem0 : (0 : ι → ℂ) ∈ Metric.ball 0 ρ := Metric.mem_ball_self H.pos

theorem T_cont {D : ℕ} (hD : 1 ≤ D) {lam : ι → ℂ} (hl : lam ∈ Metric.ball 0 ρ) (y : ℂ) :
    ContinuousAt (fun p : (ι → ℂ) × ℂ => T D p.1 p.2) (lam, y) :=
  (H.cont D hD).continuousAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hl, mem_univ _⟩)

include hd hz

/-- (4.11) for the reduced eigenvalues at zero displacement. -/
theorem residual {D : ℕ} (hD : 1 ≤ D) (y : ℂ) :
    Tr D 0 y = chi z D * ∏ ν, resid ϕ (t * Complex.I) (k ν + 1) D (c ν - y) := by
  refine cancel_entire (P := remP ϕ (t * Complex.I) k c D 0) (f := Tr D 0)
    (g := fun y => chi z D * ∏ ν, resid ϕ (t * Complex.I) (k ν + 1) D (c ν - y)) (H.entire 0 H.mem0 D hD) ?_
    (remP_diff hd D 0).continuous (by simpa using remP_up (t := t) (k := k) (c := c) hz D 0 0) (fun y => ?_) y
  · unfold resid; fun_prop
  · rw [← H.reduced 0 H.mem0 D hD, H.vacuum D hD, mul_assoc]
    unfold remP
    rw [← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun ν _ => vac_split (k ν) hD _

theorem Tr_ne (ht : 0 < t) {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : |y.im| ≤ t) : Tr D 0 y ≠ 0 := by
  rw [H.residual hd hz hD]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (chi_pos z hD).ne') (Finset.prod_ne_zero_iff.2 fun ν _ => resid_ne ht hz _ _ ?_)
  simpa using hy

/-- Every reduced eigenvalue is continuous in (λ, y) at λ = 0, also at the zeros of the removed factors. -/
theorem Tr_cont {D : ℕ} (hD : 1 ≤ D) (y₀ : ℂ) : ContinuousAt (fun p : (ι → ℂ) × ℂ => Tr D p.1 p.2) (0, y₀) := by
  set P := fun p : (ι → ℂ) × ℂ => remP ϕ (t * Complex.I) k c D p.1 p.2
  have hP : Continuous P := remP_cont hd D
  have hb : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), lam ∈ Metric.ball (0 : ι → ℂ) ρ := Metric.ball_mem_nhds _ H.pos
  obtain ⟨r, hr, h2⟩ := circle_free (t := t) (k := k) (c := c) hd hz D 0 y₀
  have h3 : ∀ ε > 0, ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ y ∈ Metric.sphere y₀ r, ‖Tr D lam y - Tr D 0 y‖ ≤ ε := fun ε hε => by
    refine (isCompact_sphere y₀ r).eventually_forall_of_forall_eventually (P := fun lam y => ‖Tr D lam y - Tr D 0 y‖ ≤ ε)
      fun y hy => ?_
    have c0 : ContinuousAt (fun p : (ι → ℂ) × ℂ => ((0 : ι → ℂ), p.2)) (0, y) := by fun_prop
    have c1 : ContinuousAt (fun p : (ι → ℂ) × ℂ => T D p.1 p.2 / P p) (0, y) :=
      (H.T_cont hD H.mem0 y).div hP.continuousAt (h2 y hy)
    have c2 : ContinuousAt (fun p : (ι → ℂ) × ℂ => T D 0 p.2 / P (0, p.2)) (0, y) :=
      ContinuousAt.comp (f := fun p : (ι → ℂ) × ℂ => ((0 : ι → ℂ), p.2)) (g := fun p => T D p.1 p.2 / P p) c1 c0
    have c3 := (c1.sub c2).norm
    have c4 : ∀ᶠ p in 𝓝 ((0 : ι → ℂ), y), ‖T D p.1 p.2 / P p - T D 0 p.2 / P (0, p.2)‖ < ε :=
      c3.eventually_lt continuousAt_const (by simpa using hε)
    have c5 : ∀ᶠ p in 𝓝 ((0 : ι → ℂ), y), P p ≠ 0 := hP.continuousAt.eventually_ne (h2 y hy)
    have c6 : ∀ᶠ p in 𝓝 ((0 : ι → ℂ), y), P (0, p.2) ≠ 0 :=
      (ContinuousAt.comp (f := fun p : (ι → ℂ) × ℂ => ((0 : ι → ℂ), p.2)) (g := P) hP.continuousAt c0).eventually_ne (h2 y hy)
    filter_upwards [c4, c5, c6, (continuous_fst.tendsto ((0 : ι → ℂ), y)).eventually hb] with p h4 h5 h6 h7
    rw [H.reduced _ h7 D hD, H.reduced 0 H.mem0 D hD, mul_div_cancel_right₀ _ h5, mul_div_cancel_right₀ _ h6] at h4
    exact h4.le
  have h4 : Tendsto (fun p : (ι → ℂ) × ℂ => Tr D p.1 p.2 - Tr D 0 p.2) (𝓝 (0, y₀)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(continuous_fst.tendsto ((0 : ι → ℂ), y₀)).eventually ((h3 (ε/2) (half_pos hε)).and hb),
      (continuous_snd.tendsto ((0 : ι → ℂ), y₀)).eventually (Metric.closedBall_mem_nhds y₀ hr)] with p h5 h6
    rw [dist_zero_right]
    have h7 := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun y => Tr D p.1 y - Tr D 0 y) (C := ε/2)
      (Metric.isBounded_ball (x := y₀) (r := r))
      ((H.entire _ h5.2 D hD).sub (H.entire 0 H.mem0 D hD)).diffContOnCl
      (fun y hy => h5.1 y (by rwa [frontier_ball y₀ hr.ne'] at hy)) (by rwa [closure_ball y₀ hr.ne'])
    linarith
  have h5 : ContinuousAt (fun p : (ι → ℂ) × ℂ => Tr D 0 p.2) (0, y₀) :=
    ((H.entire 0 H.mem0 D hD).continuous.comp continuous_snd).continuousAt
  have h6 := h4.add h5
  rw [zero_add] at h6
  refine h6.congr fun p => ?_
  simp

/-- **The reduced eigenvalues are holomorphic in λ** at every y (07_thermal.tex:29-31), also at the zeros of the removed
factors. -/
theorem Tr_holo {D : ℕ} (hD : 1 ≤ D) (y₀ : ℂ) :
    DifferentiableOn ℂ (fun lam => Tr D lam y₀) (Metric.ball (0 : ι → ℂ) ρ) := by
  intro lam₀ hl₀
  refine DifferentiableAt.differentiableWithinAt ?_
  set P := fun p : (ι → ℂ) × ℂ => remP ϕ (t * Complex.I) k c D p.1 p.2
  have hP : Continuous P := remP_cont hd D
  obtain ⟨r, hr, h2⟩ := circle_free (t := t) (k := k) (c := c) hd hz D lam₀ y₀
  have c1 : ∀ y ∈ Metric.sphere y₀ r, ContinuousAt (fun p : (ι → ℂ) × ℂ => T D p.1 p.2 / P p) (lam₀, y) := fun y hy =>
    (H.T_cont hD hl₀ y).div hP.continuousAt (h2 y hy)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ Metric.sphere y₀ r, ‖T D lam₀ y / P (lam₀, y)‖ ≤ M := by
    refine (isCompact_sphere y₀ r).exists_bound_of_continuousOn fun y hy => ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp (f := fun y : ℂ => (lam₀, y)) (g := fun p => T D p.1 p.2 / P p) (c1 y hy) (by fun_prop)
  have h3 : ∀ᶠ lam in 𝓝 lam₀, ∀ y ∈ Metric.sphere y₀ r, P (lam, y) ≠ 0 ∧ ‖T D lam y / P (lam, y)‖ ≤ M + 1 := by
    refine (isCompact_sphere y₀ r).eventually_forall_of_forall_eventually
      (P := fun lam y => P (lam, y) ≠ 0 ∧ ‖T D lam y / P (lam, y)‖ ≤ M + 1) fun y hy => ?_
    have c2 : ∀ᶠ p in 𝓝 (lam₀, y), ‖T D p.1 p.2 / P p‖ < M + 1 :=
      (c1 y hy).norm.eventually_lt continuousAt_const (by linarith [hM y hy])
    filter_upwards [c2, hP.continuousAt.eventually_ne (h2 y hy)] with p h4 h5
    exact ⟨h5, h4.le⟩
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (Metric.isOpen_ball.mem_nhds hl₀))
  obtain ⟨A, hA⟩ := Taylor.cauchy_functional (W := ℂ) hr
  have hs : ∀ θ, y₀ + circleMap 0 r θ ∈ Metric.sphere y₀ r := fun θ => by simp [abs_of_pos hr]
  have hTr : ∀ lam ∈ Metric.ball lam₀ δ, ∀ y ∈ Metric.sphere y₀ r, Tr D lam y = T D lam y / P (lam, y) := fun lam hl y hy => by
    rw [H.reduced lam (h4 lam hl).2 D hD]
    exact (mul_div_cancel_right₀ _ ((h4 lam hl).1 y hy).1).symm
  set F := fun (lam : ι → ℂ) (θ : ℝ) => circleMap 0 r θ * Tr D lam (y₀ + circleMap 0 r θ)
  have F1 : ∀ lam ∈ Metric.ball lam₀ δ, Continuous (F lam) := fun lam hl =>
    (continuous_circleMap 0 r).mul ((H.entire lam (h4 lam hl).2 D hD).continuous.comp
      (continuous_const.add (continuous_circleMap 0 r)))
  have F2 : ∀ lam ∈ Metric.ball lam₀ δ, ∀ θ, ‖F lam θ‖ ≤ r * (M + 1) := fun lam hl θ => by
    have h5 : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr]
    rw [norm_mul, h5, hTr lam hl _ (hs θ)]
    exact mul_le_mul_of_nonneg_left ((h4 lam hl).1 _ (hs θ)).2 hr.le
  have F3 : ∀ θ, DifferentiableOn ℂ (fun lam => F lam θ) (Metric.ball lam₀ δ) := fun θ => by
    have h5 : DifferentiableOn ℂ (fun lam => T D lam (y₀ + circleMap 0 r θ) * (P (lam, y₀ + circleMap 0 r θ))⁻¹)
        (Metric.ball lam₀ δ) :=
      ((H.holo D hD _).mono fun lam hl => (h4 lam hl).2).mul
        ((remP_diff_lam hd D _).differentiableOn.inv fun lam hl => ((h4 lam hl).1 _ (hs θ)).1)
    exact (h5.congr fun lam hl => by rw [hTr lam hl _ (hs θ), div_eq_mul_inv]).const_mul _
  have h5 := A.differentiableAt.comp lam₀ (Taylor.differentiableAt_toB hδ F1 F2 F3)
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds lam₀ hδ] with lam hl
  have h6 : Differentiable ℂ fun ζ : ℂ => Tr D lam (y₀ + ζ) :=
    (H.entire lam (h4 lam hl).2 D hD).comp (differentiable_id.const_add _)
  have h7 := hA (fun ζ => ζ * Tr D lam (y₀ + ζ)) (Taylor.toB (F lam)) (differentiable_id.mul h6).differentiableOn
    fun θ => Taylor.toB_apply (F1 lam hl) (F2 lam hl) θ
  have h8 : HasDerivAt (fun ζ : ℂ => ζ * Tr D lam (y₀ + ζ))
      (1 * Tr D lam (y₀ + 0) + 0 * deriv (fun ζ => Tr D lam (y₀ + ζ)) 0) 0 :=
    (hasDerivAt_id (0:ℂ)).mul (h6 0).hasDerivAt
  rw [h8.deriv, one_mul, zero_mul, add_zero, add_zero] at h7
  exact h7

/-- **Finitely many levels** (07_thermal.tex:10-12): for one D the ratio is within 1/2 of one on every compact subset of the
closed strip, for small λ. -/
theorem near_compact (ht : 0 < t) {D : ℕ} (hD : 1 ≤ D) {K : Set ℂ} (hK : IsCompact K) (hKt : ∀ y ∈ K, |y.im| ≤ t) :
    ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ y ∈ K, ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2 := by
  refine hK.eventually_forall_of_forall_eventually (P := fun lam y => ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2) fun y hy => ?_
  have h0 := H.Tr_ne hd hz ht hD (hKt y hy)
  have c1 := H.Tr_cont hd hz hD y
  have c2 : ContinuousAt (fun p : (ι → ℂ) × ℂ => Tr D 0 p.2) (0, y) :=
    ((H.entire 0 H.mem0 D hD).continuous.comp continuous_snd).continuousAt
  have c3 : ContinuousAt (fun p : (ι → ℂ) × ℂ => ‖Tr D p.1 p.2 / Tr D 0 p.2 - 1‖) (0, y) :=
    ((c1.div c2 h0).sub continuousAt_const).norm
  have c4 : ∀ᶠ p in 𝓝 ((0 : ι → ℂ), y), ‖Tr D p.1 p.2 / Tr D 0 p.2 - 1‖ < 1/2 :=
    c3.eventually_lt continuousAt_const (by simp [div_self h0])
  filter_upwards [c4] with p hp
  exact hp.le

/-- **The levels and rapidities with a lower bound** (07_thermal.tex:14-33): where the values (3.23) are at least
χ_D (c' U_D)^n and the removed factors at λ and at 0 are comparable, the ratio is within 1/2 of one on a ball whose radius depends
only on C', c', n and the comparison constant N. -/
theorem near_region {C' c' N : ℝ} (hc' : 0 < c')
    (hC : ∀ D : ℕ, 1 ≤ D → ∀ lam ∈ Metric.ball (0 : ι → ℂ) ρ, ∀ y : ℂ, |y.im| ≤ t →
      ‖T D lam y‖ ≤ chi z D * (C' * W D y) ^ (2 * ∑ ν, k ν))
    {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : |y.im| ≤ t) (hW : 0 < W D y)
    (hlow : chi z D * (c' * W D y) ^ (2 * ∑ ν, k ν) ≤ ‖T D 0 y‖)
    (hP : ∀ lam ∈ Metric.ball (0 : ι → ℂ) ρ, remP ϕ (t * Complex.I) k c D lam y ≠ 0 ∧
      ‖remP ϕ (t * Complex.I) k c D 0 y‖ ≤ N * ‖remP ϕ (t * Complex.I) k c D lam y‖)
    {lam : ι → ℂ} (hl : ‖lam‖ ≤ ρ / (2 * ((|C'| / c') ^ (2 * ∑ ν, k ν) * N + 1))) : ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2 := by
  set n := 2 * ∑ ν, k ν
  have hχ := chi_pos z hD
  have hT0 : 0 < ‖T D 0 y‖ := lt_of_lt_of_le (by positivity) hlow
  have e : ∀ lam ∈ Metric.ball (0 : ι → ℂ) ρ, Tr D lam y = T D lam y / remP ϕ (t * Complex.I) k c D lam y := fun lam h => by
    rw [H.reduced lam h D hD, mul_div_cancel_right₀ _ (hP lam h).1]
  have h0 := hP 0 H.mem0
  have hTr : Tr D 0 y ≠ 0 := by
    rw [e 0 H.mem0]; exact div_ne_zero (norm_pos_iff.1 hT0) h0.1
  refine schwarz_near (f := fun lam => Tr D lam y / Tr D 0 y) H.pos ?_ (div_self hTr) (fun lam h => ?_) hl
  · have h1 : DifferentiableOn ℂ (fun lam => T D lam y * (remP ϕ (t * Complex.I) k c D lam y)⁻¹) (Metric.ball 0 ρ) :=
      (H.holo D hD y).mul ((remP_diff_lam hd D y).differentiableOn.inv fun lam h => (hP lam h).1)
    simp only [div_eq_mul_inv]
    exact (h1.congr fun lam h => by rw [e lam h, div_eq_mul_inv]).mul_const _
  · have h1 : ‖T D lam y‖ ≤ (|C'| / c') ^ n * ‖T D 0 y‖ := by
      refine (hC D hD lam h y hy).trans ?_
      have h2 : (C' * W D y) ^ n ≤ (|C'| / c') ^ n * (c' * W D y) ^ n := by
        rw [← mul_pow]
        refine (le_abs_self _).trans ?_
        rw [abs_pow, abs_mul, abs_of_pos hW]
        refine (congrArg (· ^ n) ?_).le
        field_simp
      calc chi z D * (C' * W D y) ^ n ≤ chi z D * ((|C'| / c') ^ n * (c' * W D y) ^ n) :=
            mul_le_mul_of_nonneg_left h2 hχ.le
        _ = (|C'| / c') ^ n * (chi z D * (c' * W D y) ^ n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
    have h2 := hP lam h
    have h3 : 0 < ‖remP ϕ (t * Complex.I) k c D lam y‖ := norm_pos_iff.2 h2.1
    have h4 : 0 < ‖remP ϕ (t * Complex.I) k c D 0 y‖ := norm_pos_iff.2 h0.1
    rw [e lam h, e 0 H.mem0, norm_div, norm_div, norm_div, div_div_div_eq, div_le_iff₀ (by positivity)]
    calc _ ≤ ((|C'| / c') ^ n * ‖T D 0 y‖) * (N * ‖remP ϕ (t * Complex.I) k c D lam y‖) :=
          mul_le_mul h1 h2.2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- The bound of the ratios on a neighbourhood gives the data used in Section 4.2. -/
theorem fusionData (h : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ D : ℕ, 1 ≤ D → ∀ y : ℂ, |y.im| ≤ t → ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2) :
    ∃ U ⊆ Metric.ball (0 : ι → ℂ) ρ, FusionData ϕ t z k c U T Tr ∧
      ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U := by
  refine ⟨Metric.ball 0 ρ ∩ {lam | ∀ D : ℕ, 1 ≤ D → ∀ y : ℂ, |y.im| ≤ t → ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2}, inter_subset_left,
    { nhds := Filter.inter_mem (Metric.ball_mem_nhds _ H.pos) h
      first := fun lam hl => H.first lam hl.1
      fusion := fun lam hl => H.fusion lam hl.1
      reduced := fun lam hl => H.reduced lam hl.1
      entire := fun lam hl => H.entire lam hl.1
      vacuum := H.vacuum
      near := fun lam hl => hl.2 }, fun D hD y => (H.Tr_holo hd hz hD y).mono inter_subset_left⟩

end ChainData

theorem dim_le (k : ι → ℕ) (ν : ι) : k ν + 1 ≤ (∑ ν, k ν) + 1 :=
  Nat.succ_le_succ (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ν))

/-- **The common neighbourhood on the line** (07_thermal.tex:10-33): all ratios 𝒯̃_D(x; λ)/𝒯̃_D(x; 0) with D ≥ 1 and |Im x| ≤ t
are within 1/2 of one on one neighbourhood of λ = 0.  There the reduced eigenvalues are holomorphic in λ. -/
theorem fusionData_isotropic {t z ρ : ℝ} (ht : 0 < t) {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}
    (H : ChainData phiR t z k c (fun D y => D + |y.re|) ρ T Tr) :
    ∃ U ⊆ Metric.ball (0 : ι → ℂ) ρ, FusionData phiR t z k c U T Tr ∧
      ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U := by
  obtain ⟨C', hC⟩ := H.upper
  obtain ⟨c₁, hc₁, hlow⟩ := vacuum_lower_isotropic ht z k c
  set c' := min c₁ (1/8)
  have hc' : 0 < c' := lt_min hc₁ (by norm_num)
  set n := 2 * ∑ ν, k ν
  set D₀ := (∑ ν, k ν) + 1
  set R := 2 * ∑ ν, |c ν| + ρ + D₀
  have hρ := H.pos
  have hS : 0 ≤ ∑ ν, |c ν| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcS : ∀ ν, |c ν| ≤ ∑ ν, |c ν| := fun ν =>
    Finset.single_le_sum (f := fun ν => |c ν|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
  have h1 : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ‖lam‖ < ρ / (2 * ((|C'| / c') ^ n * 2 ^ n + 1)) := by
    have := Metric.ball_mem_nhds (0 : ι → ℂ) (show 0 < ρ / (2 * ((|C'| / c') ^ n * 2 ^ n + 1)) by positivity)
    filter_upwards [this] with lam hl
    exact mem_ball_zero_iff.1 hl
  have h2 : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ D ∈ Finset.Icc 1 D₀, ∀ y ∈ Icc (-R) R ×ℂ Icc (-t) t,
      ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2 :=
    (Filter.eventually_all_finset _).2 fun D hD => H.near_compact phiR_diff phiR_im ht (Finset.mem_Icc.1 hD).1
      (isCompact_Icc.reProdIm isCompact_Icc) fun y hy => abs_le.2 (Complex.mem_reProdIm.1 hy).2
  refine H.fusionData phiR_diff phiR_im ?_
  filter_upwards [h1, h2] with lam h3 h4 D hD y hy
  have hW : (0:ℝ) < D + |y.re| := by
    have : (1:ℝ) ≤ D := by exact_mod_cast hD
    positivity
  have hv : ∀ w : ℝ, 0 ≤ w → w ≤ ‖∏ ν, Qs phiR (t * Complex.I) (k ν) (c ν - y + D * (t * Complex.I)) *
      Qs phiR (t * Complex.I) (k ν) (c ν - y - D * (t * Complex.I))‖ → chi z D * w ≤ ‖T D 0 y‖ := fun w _ hw => by
    rw [H.vacuum D hD, norm_mul, Complex.norm_real, Real.norm_of_nonneg (chi_pos z hD).le]
    exact mul_le_mul_of_nonneg_left hw (chi_pos z hD).le
  rcases le_or_gt D₀ D with h5 | h5
  · -- no factors are removed
    have h6 : ∀ ν, k ν + 1 ≤ D := fun ν => (dim_le k ν).trans h5
    refine H.near_region phiR_diff phiR_im hc' hC hD hy hW ?_ (fun lam hl => ?_) h3.le
    · have h7 := hlow D hD h6 y hy
      rw [← H.vacuum D hD] at h7
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (chi_pos z hD).le) h7
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hW.le
    · rw [remP_one h6, remP_one h6]
      exact ⟨one_ne_zero, by rw [norm_one, mul_one]; exact one_le_pow₀ one_le_two⟩
  · rcases le_or_gt |y.re| R with h6 | h6
    · exact h4 D (Finset.mem_Icc.2 ⟨hD, h5.le⟩) y (Complex.mem_reProdIm.2 ⟨abs_le.1 h6, abs_le.1 hy⟩)
    · -- large |Re y|
      have hDR : (D:ℝ) ≤ D₀ := by exact_mod_cast h5.le
      have h7 : ∀ ν, |y.re| / 2 ≤ |c ν - y.re| ∧ ρ ≤ |c ν - y.re| ∧ (D:ℝ) ≤ |y.re| := fun ν => by
        have h8 := abs_sub_abs_le_abs_sub y.re (c ν)
        rw [abs_sub_comm] at h8
        have h9 := hcS ν
        have h10 := abs_nonneg (c ν)
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      refine H.near_region phiR_diff phiR_im hc' hC hD hy hW (hv _ (by positivity) ?_) (fun lam hl => ?_) h3.le
      · refine vac_lower (by positivity) fun ν i hi => ?_
        have h8 := h7 ν
        have key : ∀ u : ℂ, u.re = c ν - y.re → c' * (D + |y.re|) ≤ ‖phiR u‖ := fun u hu => by
          have h9 : |c ν - y.re| ≤ ‖u‖ := by rw [← hu]; exact Complex.abs_re_le_norm u
          have h10 : c' * (D + |y.re|) ≤ 1/8 * (D + |y.re|) := mul_le_mul_of_nonneg_right (min_le_right _ _) hW.le
          unfold phiR
          rw [norm_div, Complex.norm_two]
          linarith
        exact ⟨key _ (re_shift (k ν) D i (c ν) y).1, key _ (re_shift (k ν) D i (c ν) y).2⟩
      · exact remP_far hρ hD (fun ν => (h7 ν).2.1) (mem_ball_zero_iff.1 hl)

/-- **The common neighbourhood on the circle** (07_thermal.tex:10-33), for transfer eigenvalues with the period 2π. -/
theorem fusionData_easyAxis {t z ρ : ℝ} (ht : 0 < t) {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}
    (H : ChainData phiT t z k c (fun D _ => Real.exp (D * t / 2)) ρ T Tr)
    (hp : ∀ lam ∈ Metric.ball (0 : ι → ℂ) ρ, ∀ D, 1 ≤ D → ∀ y, T D lam (y + 2 * π) = T D lam y) :
    ∃ U ⊆ Metric.ball (0 : ι → ℂ) ρ, FusionData phiT t z k c U T Tr ∧
      ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U := by
  obtain ⟨C', hC⟩ := H.upper
  obtain ⟨c', hc', hlow⟩ := vacuum_lower_easyAxis ht z k c
  set n := 2 * ∑ ν, k ν
  set D₀ := (∑ ν, k ν) + 1
  have hρ := H.pos
  have h1 : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ‖lam‖ < ρ / (2 * ((|C'| / c') ^ n * 1 + 1)) := by
    have := Metric.ball_mem_nhds (0 : ι → ℂ) (show 0 < ρ / (2 * ((|C'| / c') ^ n * 1 + 1)) by positivity)
    filter_upwards [this] with lam hl
    exact mem_ball_zero_iff.1 hl
  have h2 : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ D ∈ Finset.Icc 1 D₀, ∀ y ∈ Icc 0 (2 * π) ×ℂ Icc (-t) t,
      ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2 :=
    (Filter.eventually_all_finset _).2 fun D hD => H.near_compact phiT_diff phiT_im ht (Finset.mem_Icc.1 hD).1
      (isCompact_Icc.reProdIm isCompact_Icc) fun y hy => abs_le.2 (Complex.mem_reProdIm.1 hy).2
  have per : ∀ lam ∈ Metric.ball (0 : ι → ℂ) ρ, ∀ D, 1 ≤ D → Function.Periodic (Tr D lam) (2 * π) := fun lam hl D hD =>
    fun y => by
      refine cancel_entire (f := fun y => Tr D lam (y + 2 * π)) (g := Tr D lam) (P := remP phiT (t * Complex.I) k c D lam)
        ((H.entire lam hl D hD).comp (differentiable_id.add_const _)) (H.entire lam hl D hD)
        (remP_diff phiT_diff D lam).continuous (by simpa using remP_up (t := t) (k := k) (c := c) phiT_im D lam 0)
        (fun y => ?_) y
      rw [← H.reduced lam hl D hD y, ← hp lam hl D hD y, H.reduced lam hl D hD (y + 2 * π), remP_per phiT_per]
  refine H.fusionData phiT_diff phiT_im ?_
  filter_upwards [h1, h2, Metric.ball_mem_nhds (0 : ι → ℂ) hρ] with lam h3 h4 hl D hD y hy
  rcases le_or_gt D₀ D with h5 | h5
  · have h6 : ∀ ν, k ν + 1 ≤ D := fun ν => (dim_le k ν).trans h5
    refine H.near_region phiT_diff phiT_im hc' hC hD hy (Real.exp_pos _) ?_ (fun lam hl => ?_) h3.le
    · have h7 := hlow D hD h6 y hy
      rwa [← H.vacuum D hD] at h7
    · rw [remP_one h6, remP_one h6]
      exact ⟨one_ne_zero, by rw [norm_one, one_mul]⟩
  · obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos y.re 0
    have e : y = (y - m * (2 * π)) + m * (2 * π) := by ring
    have h6 : y - m * (2 * π) ∈ Icc 0 (2 * π) ×ℂ Icc (-t) t := by
      rw [Complex.mem_reProdIm]
      have r1 : (y - m * (2 * π)).re = y.re - m • (2 * π) := by simp
      have r2 : (y - m * (2 * π)).im = y.im := by simp
      rw [r1, r2]
      refine ⟨⟨hm.1, ?_⟩, abs_le.1 hy⟩
      have := hm.2
      rw [zero_add] at this
      exact this.le
    have h7 := h4 D (Finset.mem_Icc.2 ⟨hD, h5.le⟩) _ h6
    rwa [← (per lam hl D hD).int_mul m, ← (per 0 H.mem0 D hD).int_mul m, ← e] at h7

#print axioms fusionData_isotropic
#print axioms fusionData_easyAxis
end XXZ.AnnalsGibbs.TBA.Column
end
