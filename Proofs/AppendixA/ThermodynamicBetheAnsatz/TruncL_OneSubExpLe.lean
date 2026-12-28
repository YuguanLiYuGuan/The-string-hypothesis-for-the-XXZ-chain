import AnnalsGibbs.ClaudeTBATruncH
import AnnalsGibbs.ClaudeTBAGapC15
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
The lower bounds (B.2) and (6.2) of |1 + Ψ| away from the zeros of 1 + Ψ, and the bound O(L) for the number of these
zeros (13b_precision.tex:76-87, 208-210; appendices/fus_roots.tex:76-115).

Let Ψ be holomorphic without zeros on an open set, σ = ±1 and p' = σΨ'/(2πiNΨ), with Re p' ≥ b₀ > 0.  Then the zeros of 1 + Ψ
are simple, a disc of radius R contains at most 4NMR + 1 of them if |p'| ≤ M, and
|1 + Ψ(w)| ≥ ⅓ min(1, Nb₀R) max(1,|Ψ(w)|) if the disc of radius R about w contains none of them.  With N = rL these are the two
premises on the zeros of 1 + Ψ_U in `count_isotropic_prob` and its companions.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Raw
open Har (dph)

/-! ### The exponential function near -1 -/

theorem one_sub_exp_le {ξ : ℂ} (h0 : ξ.re ≤ 0) (h : |ξ.im| ≤ π) : min 1 ‖ξ‖ ≤ 3 * ‖1 - Complex.exp ξ‖ := by
  have k1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have k2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have k3 := Real.exp_pos (-1)
  rcases le_total ξ.re (-1) with h1 | h1
  · have h2 := norm_sub_norm_le (1:ℂ) (Complex.exp ξ)
    rw [norm_one, Complex.norm_exp] at h2
    have h3 : Real.exp ξ.re ≤ 1/2 := by
      have h4 := Real.exp_le_exp.2 h1
      have h5 := Real.add_one_le_exp (1:ℝ)
      nlinarith
    have := min_le_left 1 ‖ξ‖
    linarith
  · refine (min_le_right _ _).trans ?_
    have e1 : ‖1 - Complex.exp ξ‖^2 = (1 - Real.exp ξ.re)^2 + 2 * Real.exp ξ.re * (1 - Real.cos ξ.im) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.exp_re, Complex.exp_im]
      linear_combination (Real.exp ξ.re)^2 * Real.sin_sq_add_cos_sq ξ.im
    have h2 := Real.cos_le_one_sub_mul_cos_sq h
    set E := Real.exp ξ.re with hE
    have h3 : 1/3 ≤ E := by
      have h4 := Real.exp_le_exp.2 h1
      nlinarith
    have h4 : -ξ.re / 2 ≤ 1 - E := by
      have h5 := Real.add_one_le_exp (-ξ.re)
      have h6 : E * Real.exp (-ξ.re) = 1 := by rw [hE, ← Real.exp_add]; simp
      nlinarith
    have h5 : ξ.re^2 ≤ 4 * (1 - E)^2 := by nlinarith
    have h6 : ξ.im^2 ≤ 9 * (2 * E * (1 - Real.cos ξ.im)) := by
      have p := Real.pi_pos
      have p2 : π^2 ≤ 12 := by nlinarith [Real.pi_lt_d2]
      have h7 : 2 / π^2 * ξ.im^2 ≤ 1 - Real.cos ξ.im := by linarith
      have h8 : ξ.im^2 / 6 ≤ 2 / π^2 * ξ.im^2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [sq_nonneg ξ.im]
      nlinarith [sq_nonneg ξ.im]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, e1, Complex.sq_norm, Complex.normSq_apply]
    nlinarith

/-- |1 - e^ξ| ≥ ⅓ min(1,|ξ|) max(1,|e^ξ|) for |Im ξ| ≤ π. -/
theorem one_sub_exp {ξ : ℂ} (h : |ξ.im| ≤ π) : min 1 ‖ξ‖ * max 1 ‖Complex.exp ξ‖ ≤ 3 * ‖1 - Complex.exp ξ‖ := by
  rcases le_total ξ.re 0 with h0 | h0
  · rw [max_eq_left (by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 h0), mul_one]
    exact one_sub_exp_le h0 h
  · have h1 := one_sub_exp_le (ξ := -ξ) (by simpa using h0) (by simpa using h)
    have e : 1 - Complex.exp ξ = -(Complex.exp ξ * (1 - Complex.exp (-ξ))) := by
      rw [mul_sub, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring
    rw [max_eq_right (by rw [Complex.norm_exp]; exact Real.one_le_exp h0), e, norm_neg, norm_mul]
    rw [norm_neg] at h1
    nlinarith [norm_nonneg (Complex.exp ξ)]

/-- |1 + e^ζ| ≥ ⅓ min(1,ρ) max(1,|e^ζ|) if ζ has distance at least ρ from every odd multiple of πi. -/
theorem one_add_exp {ζ : ℂ} {ρ : ℝ} (h : ∀ k : ℤ, ρ ≤ ‖ζ - (π * Complex.I + k * (2 * π * Complex.I))‖) :
    min 1 ρ * max 1 ‖Complex.exp ζ‖ ≤ 3 * ‖1 + Complex.exp ζ‖ := by
  set k := ⌊ζ.im / (2*π)⌋ with hk
  have h5 := h k
  set ξ := ζ - (π * Complex.I + k * (2 * π * Complex.I)) with hξ
  have h1 : Complex.exp ζ = -Complex.exp ξ := by
    rw [show ζ = ξ + (π * Complex.I + k * (2 * π * Complex.I)) by rw [hξ]; ring, Complex.exp_add, Complex.exp_add,
      Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
    ring
  have h2 : |ξ.im| ≤ π := by
    have e : ξ.im = ζ.im - (π + k * (2*π)) := by rw [hξ]; simp
    have p := Real.pi_pos
    have h3 := Int.floor_le (ζ.im / (2*π))
    have h4 := Int.lt_floor_add_one (ζ.im / (2*π))
    rw [← hk, le_div_iff₀ (by positivity)] at h3
    rw [← hk, div_lt_iff₀ (by positivity)] at h4
    rw [e, abs_le]; constructor <;> nlinarith
  rw [h1, norm_neg, ← sub_eq_add_neg]
  exact (mul_le_mul_of_nonneg_right (min_le_min_left _ h5) (by positivity)).trans (one_sub_exp h2)

/-! ### Functions with Re P' ≥ b -/

/-- If Re P' ≥ b on a convex set, then b|z-w| ≤ |P(z)-P(w)|. -/
theorem expand {V : Set ℂ} (hV : Convex ℝ V) {P p : ℂ → ℂ} (hP : ∀ z ∈ V, HasDerivAt P (p z) z) {b : ℝ}
    (hb : ∀ z ∈ V, b ≤ (p z).re) {z w : ℂ} (hz : z ∈ V) (hw : w ∈ V) : b * ‖z - w‖ ≤ ‖P z - P w‖ := by
  rcases eq_or_ne z w with rfl | hzw
  · simp
  have h0 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have hm : ∀ s ∈ Icc (0:ℝ) 1, w + (s:ℂ) * (z - w) ∈ V := fun s hs => by
    have := hV.add_smul_sub_mem hw hz hs
    rwa [Complex.real_smul] at this
  have hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s : ℝ => (P (w + (s:ℂ) * (z - w)) * conj (z - w)).re)
      (p (w + (s:ℂ) * (z - w)) * (z - w) * conj (z - w)).re s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℂ => w + s * (z - w)) (z - w) (s:ℂ) := by
      simpa using ((hasDerivAt_id (s:ℂ)).mul_const (z - w)).const_add w
    exact (((hP _ (hm s hs)).comp (s:ℂ) h1).mul_const _).real_of_complex
  have h3 := (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv (C := b * ‖z - w‖^2)
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [(hg s (interior_subset hs)).deriv, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (hb _ (hm s (interior_subset hs))) (sq_nonneg _))
    0 (by simp) 1 (by simp) zero_le_one
  have e : (P (w + ((1:ℝ):ℂ) * (z - w)) * conj (z - w)).re - (P (w + ((0:ℝ):ℂ) * (z - w)) * conj (z - w)).re =
      ((P z - P w) * conj (z - w)).re := by
    rw [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, add_sub_cancel, sub_mul, Complex.sub_re]
  have h4 : ((P z - P w) * conj (z - w)).re ≤ ‖P z - P w‖ * ‖z - w‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  rw [e, sub_zero, mul_one] at h3
  refine le_of_mul_le_mul_right ?_ h0
  calc b * ‖z - w‖ * ‖z - w‖ = b * ‖z - w‖^2 := by ring
    _ ≤ _ := h3.trans h4

/-- On a disc a holomorphic function without zeros is the exponential of a function Φ with Φ' = Ψ'/Ψ. -/
theorem exists_log {Ψ : ℂ → ℂ} {c : ℂ} {R : ℝ} (hΨ : DifferentiableOn ℂ Ψ (ball c R)) (h0 : ∀ z ∈ ball c R, Ψ z ≠ 0) :
    ∃ Φ : ℂ → ℂ, ∀ z ∈ ball c R, HasDerivAt Φ (logDeriv Ψ z) z ∧ Complex.exp (Φ z) = Ψ z := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, by simp [ball_eq_empty.2 hR]⟩
  have hd : DifferentiableOn ℂ (logDeriv Ψ) (ball c R) := (hΨ.deriv isOpen_ball).div hΨ h0
  obtain ⟨Φ, h1, h2⟩ := hd.isExactOn_ball.with_val_at c (Complex.log (Ψ c))
  have h3 : ∀ z ∈ ball c R, HasDerivAt (fun z => Complex.exp (-Φ z) * Ψ z) 0 z := fun z hz => by
    have h4 := ((h2 z hz).fun_neg.cexp).fun_mul (hΨ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    refine h4.congr_deriv ?_
    have := h0 z hz
    rw [logDeriv_apply]; field_simp; ring
  refine ⟨Φ, fun z hz => ⟨h2 z hz, ?_⟩⟩
  have h4 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (fun z hz => (h3 z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h3 z hz).deriv) hz (mem_ball_self hR)
  beta_reduce at h4
  rw [h1, Complex.exp_neg, Complex.exp_neg, Complex.exp_log (h0 c (mem_ball_self hR)), inv_mul_cancel₀ (h0 c (mem_ball_self hR)),
    inv_mul_eq_one₀ (Complex.exp_ne_zero _)] at h4
  exact h4

/-! ### (B.2) and the number of the zeros -/

section Phase
variable {Ψ : ℂ → ℂ} {σ N b₀ M R : ℝ} {c w : ℂ}

theorem dph_deriv {Φ : ℂ → ℂ} {z : ℂ} (h : HasDerivAt Φ (logDeriv Ψ z) z) :
    HasDerivAt (fun z => σ * (Φ z / N) / (2 * π * Complex.I)) (dph σ N Ψ z) z := ((h.div_const _).const_mul _).div_const _

theorem dph_norm (hσ : σ * σ = 1) (hN : 0 < N) (a b : ℂ) :
    ‖(σ:ℂ) * (a / N) / (2 * π * Complex.I) - σ * (b / N) / (2 * π * Complex.I)‖ = ‖a - b‖ / (2 * π * N) := by
  have hs : ‖(σ:ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  rw [← sub_div, ← mul_sub, ← sub_div, (Har.div_two_pi_I _).2, norm_mul, hs, one_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hN, div_div]
  ring

/-- If Re p' ≥ b₀ on a disc and Ψ = e^Φ, then 2πNb₀|z-w| ≤ |Φ(z)-Φ(w)|. -/
theorem log_expand (hσ : σ * σ = 1) (hN : 0 < N) (hP : ∀ z ∈ ball c R, b₀ ≤ (dph σ N Ψ z).re) {Φ : ℂ → ℂ}
    (hΦ : ∀ z ∈ ball c R, HasDerivAt Φ (logDeriv Ψ z) z) {z w : ℂ} (hz : z ∈ ball c R) (hw : w ∈ ball c R) :
    2 * π * N * b₀ * ‖z - w‖ ≤ ‖Φ z - Φ w‖ := by
  have h1 := expand (convex_ball c R) (fun z hz => dph_deriv (σ := σ) (N := N) (hΦ z hz)) hP hz hw
  rw [dph_norm hσ hN, le_div_iff₀ (by positivity)] at h1
  linarith

/-- **(B.2)** (appendices/fus_roots.tex:85-91): let Ψ be holomorphic without zeros on the open disc of radius R about w,
p' = σΨ'/(2πiNΨ), σ = ±1, with Re p' ≥ b₀ > 0 there.  If 1 + Ψ has no zero in this disc, then
|1 + Ψ(w)| ≥ ⅓ min(1, Nb₀R) max(1,|Ψ(w)|). -/
theorem fus_away (hσ : σ * σ = 1) (hN : 0 < N) (hb : 0 < b₀) (hR : 0 < R) (hΨ : DifferentiableOn ℂ Ψ (ball w R))
    (h0 : ∀ z ∈ ball w R, Ψ z ≠ 0) (hP : ∀ z ∈ ball w R, b₀ ≤ (dph σ N Ψ z).re) (hz : ∀ z ∈ ball w R, 1 + Ψ z ≠ 0) :
    min 1 (N * b₀ * R) * max 1 ‖Ψ w‖ ≤ 3 * ‖1 + Ψ w‖ := by
  obtain ⟨Φ, hΦ⟩ := exists_log hΨ h0
  have hw := mem_ball_self (x := w) hR
  have p := Real.pi_pos
  have q : 0 < π * N * b₀ := by positivity
  have key : ∀ k : ℤ, π * N * b₀ * R ≤ ‖Φ w - (π * Complex.I + k * (2 * π * Complex.I))‖ := fun k => by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨R', r1, r2⟩ := exists_between (max_lt hR ((div_lt_iff₀' q).2 hlt))
    have r3 := (le_max_left _ _).trans_lt r1
    have r4 := (div_lt_iff₀' q).1 ((le_max_right _ _).trans_lt r1)
    have hsub : closedBall w R' ⊆ ball w R := closedBall_subset_ball r2
    have h1 : DiffContOnCl ℂ Φ (ball w R') :=
      DifferentiableOn.diffContOnCl_ball (fun z hz => (hΦ z hz).1.differentiableAt.differentiableWithinAt) hsub
    have h2 : ∀ z ∈ sphere w R', 2 * (π * N * b₀ * R') ≤ ‖Φ z - Φ w‖ := fun z hz => by
      have h3 := log_expand hσ hN hP (fun z hz => (hΦ z hz).1) (hsub (sphere_subset_closedBall hz)) hw
      rw [← dist_eq_norm z w, mem_sphere.1 hz] at h3
      linarith
    have h3 : ∃ᶠ z in 𝓝 w, Φ z ≠ Φ w := by
      refine (((hΦ w hw).1.eventually_ne (c := Φ w) ?_).frequently).filter_mono nhdsWithin_le_nhds
      intro h4
      have h5 := hP w hw
      unfold dph at h5
      rw [h4] at h5
      simp at h5
      linarith
    have h4 : (π * Complex.I + k * (2 * π * Complex.I) : ℂ) ∈ ball (Φ w) (2 * (π * N * b₀ * R') / 2) := by
      rw [mem_ball, dist_comm, dist_eq_norm]; linarith
    obtain ⟨z, hz1, hz2⟩ := h1.ball_subset_image_closedBall r3 h2 h3 h4
    refine hz z (hsub hz1) ?_
    rw [← (hΦ z (hsub hz1)).2, hz2, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
    ring
  have h1 := one_add_exp key
  rw [(hΦ w hw).2] at h1
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_min_left _ ?_) (by positivity)) h1
  have := Real.two_le_pi
  have h2 : 0 < N * b₀ * R := by positivity
  nlinarith

/-- A zero of 1 + Ψ at which p' ≠ 0 is simple. -/
theorem zero_simple {U : Set ℂ} (hU : IsOpen U) (hΨ : DifferentiableOn ℂ Ψ U) {z : ℂ} (hz : z ∈ U) (h1 : 1 + Ψ z = 0)
    (hP : dph σ N Ψ z ≠ 0) : analyticOrderAt (fun z => 1 + Ψ z) z = 1 := by
  have hn := hU.mem_nhds hz
  refine ((analyticAt_const.fun_add (hΨ.analyticAt hn))).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h1 fun h2 => hP ?_
  rw [deriv_const_add] at h2
  unfold dph
  rw [logDeriv_apply, h2]; simp

/-- A disc of radius R in which Re p' ≥ b₀ > 0 and |p'| ≤ M contains at most 4NMR + 1 zeros of 1 + Ψ. -/
theorem zeros_ball (hσ : σ * σ = 1) (hN : 0 < N) (hb : 0 < b₀) (hR : 0 < R) (hΨ : DifferentiableOn ℂ Ψ (ball c R))
    (h0 : ∀ z ∈ ball c R, Ψ z ≠ 0) (hP : ∀ z ∈ ball c R, b₀ ≤ (dph σ N Ψ z).re) (hM : ∀ z ∈ ball c R, ‖dph σ N Ψ z‖ ≤ M) :
    {z ∈ ball c R | 1 + Ψ z = 0}.Finite ∧ ({z ∈ ball c R | 1 + Ψ z = 0}.ncard : ℝ) ≤ 4 * N * M * R + 1 := by
  have p := Real.pi_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_ball_self hR))
  obtain ⟨Φ, hΦ⟩ := exists_log hΨ h0
  set S := {z ∈ ball c R | 1 + Ψ z = 0} with hS
  -- the level k(z) of a zero
  have h1 : ∀ z ∈ S, ∃ k : ℤ, Φ z = π * Complex.I + k * (2 * π * Complex.I) := fun z hz => by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [(hΦ z hz.1).2, Complex.exp_pi_mul_I]
    linear_combination hz.2
  choose! k hk using h1
  have h2 : ∀ z ∈ S, ∀ z' ∈ S, ‖Φ z - Φ z'‖ = 2 * π * |((k z - k z' : ℤ) : ℝ)| := fun z hz z' hz' => by
    rw [hk z hz, hk z' hz', show (π * Complex.I + k z * (2 * π * Complex.I) - (π * Complex.I + k z' * (2 * π * Complex.I)) : ℂ) =
      ((2 * π * ((k z - k z' : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  have hinj : InjOn k S := fun z hz z' hz' h => by
    have h3 := log_expand hσ hN hP (fun z hz => (hΦ z hz).1) hz.1 hz'.1
    rw [h2 z hz z' hz', h, sub_self, Int.cast_zero, abs_zero, mul_zero] at h3
    have h4 : ‖z - z'‖ ≤ 0 := by
      by_contra h5
      rw [not_le] at h5
      have : 0 < 2 * π * N * b₀ * ‖z - z'‖ := by positivity
      linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
  rcases S.eq_empty_or_nonempty with h3 | ⟨z₀, hz₀⟩
  · rw [h3]
    refine ⟨finite_empty, ?_⟩
    rw [ncard_empty, Nat.cast_zero]
    positivity
  set m := ⌊2 * N * M * R⌋ with hm
  have hm0 : 0 ≤ m := Int.floor_nonneg.2 (by positivity)
  have hmaps : ∀ z ∈ S, k z ∈ ((Finset.Icc (k z₀ - m) (k z₀ + m) : Finset ℤ) : Set ℤ) := fun z hz => by
    have h4 : ∀ z ∈ ball c R, ‖logDeriv Ψ z‖ ≤ 2 * π * N * M := fun z hz => by
      have h5 := dph_norm hσ hN (logDeriv Ψ z) 0
      rw [zero_div, mul_zero, zero_div, sub_zero, sub_zero, eq_div_iff (by positivity)] at h5
      have h6 := hM z hz
      unfold dph at h6
      rw [← h5]
      calc _ ≤ M * (2 * π * N) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = _ := by ring
    have h5 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (hΦ z hz).1.hasDerivWithinAt) h4
      (convex_ball c R) hz₀.1 hz.1
    rw [h2 z hz z₀ hz₀] at h5
    have h6 : ‖z - z₀‖ ≤ 2 * R := by
      have h7 := dist_triangle_right z z₀ c
      have h8 := mem_ball.1 hz.1
      have h9 := mem_ball.1 hz₀.1
      rw [← dist_eq_norm]; linarith
    have h7 : |((k z - k z₀ : ℤ) : ℝ)| ≤ 2 * N * M * R := by
      have h8 : 2 * π * N * M * ‖z - z₀‖ ≤ 2 * π * N * M * (2 * R) := mul_le_mul_of_nonneg_left h6 (by positivity)
      have h9 : 2 * π * |((k z - k z₀ : ℤ) : ℝ)| ≤ 2 * π * (2 * N * M * R) := by linarith
      exact le_of_mul_le_mul_left h9 (by positivity)
    have h8 : |k z - k z₀| ≤ m := Int.le_floor.2 (by rw [Int.cast_abs]; exact h7)
    rw [abs_le] at h8
    rw [Finset.mem_coe, Finset.mem_Icc]
    constructor <;> linarith [h8.1, h8.2]
  refine ⟨Finite.of_injOn hmaps hinj (Finset.finite_toSet _), ?_⟩
  have h4 := ncard_le_ncard_of_injOn k hmaps hinj (Finset.finite_toSet _)
  rw [ncard_coe_finset] at h4
  have h5 : ((Finset.Icc (k z₀ - m) (k z₀ + m)).card : ℤ) = 2 * m + 1 := by
    rw [Int.card_Icc_of_le _ _ (by linarith)]; ring
  have h6 : ((Finset.Icc (k z₀ - m) (k z₀ + m)).card : ℝ) = 2 * m + 1 := by exact_mod_cast h5
  have h7 : (S.ncard : ℝ) ≤ ((Finset.Icc (k z₀ - m) (k z₀ + m)).card : ℝ) := by exact_mod_cast h4
  have h8 := Int.floor_le (2 * N * M * R)
  rw [← hm] at h8
  linarith

end Phase

/-! ### The list of the zeros and (6.2) -/

/-- Ψ is holomorphic without zeros on U, and p' = σΨ'/(2πiNΨ) satisfies Re p' ≥ b₀ and |p'| ≤ M there. -/
structure PhaseOn (U : Set ℂ) (σ N b₀ M : ℝ) (Ψ : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ Ψ U
  ne : ∀ w ∈ U, Ψ w ≠ 0
  low : ∀ w ∈ U, b₀ ≤ (dph σ N Ψ w).re
  up : ∀ w ∈ U, ‖dph σ N Ψ w‖ ≤ M

theorem PhaseOn.mono {U U' : Set ℂ} {σ N b₀ b₀' M M' : ℝ} {Ψ : ℂ → ℂ} (h : PhaseOn U σ N b₀ M Ψ) (hU : U' ⊆ U) (hb : b₀' ≤ b₀)
    (hM : M ≤ M') : PhaseOn U' σ N b₀' M' Ψ :=
  ⟨h.hol.mono hU, fun w hw => h.ne w (hU hw), fun w hw => hb.trans (h.low w (hU hw)), fun w hw => (h.up w (hU hw)).trans hM⟩

/-- On a compact subset K of U the number of the zeros of 1 + Ψ is at most C(N+1), where C depends on K, U and M only. -/
theorem exists_card {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ N b₀ : ℝ) (Ψ : ℂ → ℂ), σ * σ = 1 → 0 < N → 0 < b₀ → PhaseOn U σ N b₀ M Ψ →
      {z ∈ K | 1 + Ψ z = 0}.Finite ∧ ({z ∈ K | 1 + Ψ z = 0}.ncard : ℝ) ≤ C * (N + 1) := by
  classical
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨t, ht, htf, hcov⟩ := hK.finite_cover_balls hδ
  refine ⟨htf.toFinset.card * (4 * M * δ + 1), by positivity, fun σ N b₀ Ψ hσ hN hb H => ?_⟩
  have h1 : ∀ c ∈ htf.toFinset, {z ∈ ball c δ | 1 + Ψ z = 0}.Finite ∧
      ({z ∈ ball c δ | 1 + Ψ z = 0}.ncard : ℝ) ≤ (4 * M * δ + 1) * (N + 1) := fun c hc => by
    have hs : ball c δ ⊆ U :=
      ((ball_subset_thickening (ht (htf.mem_toFinset.1 hc)) δ).trans (thickening_subset_cthickening δ K)).trans hδU
    obtain ⟨g1, g2⟩ := zeros_ball hσ hN hb hδ (H.hol.mono hs) (fun z hz => H.ne z (hs hz)) (fun z hz => H.low z (hs hz))
      fun z hz => H.up z (hs hz)
    refine ⟨g1, g2.trans ?_⟩
    have : 0 ≤ M * δ := by positivity
    nlinarith
  have h2 : {z ∈ K | 1 + Ψ z = 0} ⊆ ⋃ c ∈ htf.toFinset, {z ∈ ball c δ | 1 + Ψ z = 0} := fun z hz => by
    obtain ⟨c, hc, hz'⟩ := mem_iUnion₂.1 (hcov hz.1)
    exact mem_iUnion₂.2 ⟨c, htf.mem_toFinset.2 hc, hz', hz.2⟩
  have h3 : (⋃ c ∈ htf.toFinset, {z ∈ ball c δ | 1 + Ψ z = 0}).Finite :=
    htf.toFinset.finite_toSet.biUnion fun c hc => (h1 c hc).1
  refine ⟨h3.subset h2, ?_⟩
  have h4 := (ncard_le_ncard h2 h3).trans (Finset.set_ncard_biUnion_le _ _)
  calc ({z ∈ K | 1 + Ψ z = 0}.ncard : ℝ) ≤ ∑ c ∈ htf.toFinset, ({z ∈ ball c δ | 1 + Ψ z = 0}.ncard : ℝ) := by exact_mod_cast h4
    _ ≤ ∑ c ∈ htf.toFinset, (4 * M * δ + 1) * (N + 1) := Finset.sum_le_sum fun c hc => (h1 c hc).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

open Classical in
/-- Finitely many finite sets Z_j, j ∈ T, as one list of points: the multiplicity of u is the number of the j with u ∈ Z_j. -/
theorem exists_list {κ : Type*} (T : Finset κ) (Z : κ → Set ℂ) : ∃ (k : ℕ) (p : Fin k → ℂ), (∀ i, ∃ j ∈ T, p i ∈ Z j) ∧
    ((∀ j ∈ T, (Z j).Finite) → k ≤ ∑ j ∈ T, (Z j).ncard ∧ ∀ u, mul p u = (T.filter fun j => u ∈ Z j).card) := by
  by_cases h : ∀ j ∈ T, (Z j).Finite
  swap
  · exact ⟨0, Fin.elim0, fun i => i.elim0, fun h1 => absurd h1 h⟩
  have h1 : {x : κ × ℂ | x.1 ∈ T ∧ x.2 ∈ Z x.1} = ⋃ j ∈ T, Prod.mk j '' Z j := by
    ext ⟨j, z⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.mk.injEq, exists_prop]
    constructor
    · rintro ⟨a1, a2⟩; exact ⟨j, a1, z, a2, rfl, rfl⟩
    · rintro ⟨_, a1, _, a2, rfl, rfl⟩; exact ⟨a1, a2⟩
  have h2 : {x : κ × ℂ | x.1 ∈ T ∧ x.2 ∈ Z x.1}.Finite := by
    rw [h1]; exact T.finite_toSet.biUnion fun j hj => (h j hj).image _
  let e := h2.toFinset.equivFin
  have he : ∀ i, (e.symm i).1.1 ∈ T ∧ (e.symm i).1.2 ∈ Z (e.symm i).1.1 := fun i => h2.mem_toFinset.1 (e.symm i).2
  refine ⟨h2.toFinset.card, fun i => (e.symm i).1.2, fun i => ⟨_, he i⟩, fun _ => ⟨?_, fun u => ?_⟩⟩
  · rw [← ncard_eq_toFinset_card _ h2, h1]
    exact (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun j hj => ncard_image_le (h j hj))
  · unfold mul
    refine Finset.card_bij (fun i _ => (e.symm i).1.1) (fun i hi => ?_) (fun i hi i' hi' h3 => ?_) fun j hj => ?_
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨(he i).1, hi.2 ▸ (he i).2⟩
    · rw [Finset.mem_filter] at hi hi'
      exact e.symm.injective (Subtype.ext (Prod.ext h3 (hi.2.trans hi'.2.symm)))
    · rw [Finset.mem_filter] at hj
      refine ⟨e ⟨(j,u), h2.mem_toFinset.2 hj⟩, ?_, by rw [e.symm_apply_apply]⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by beta_reduce; rw [e.symm_apply_apply]⟩

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {κ : Type*} {Ψ : κ → (Σ L, Ω L) → ℂ → ℂ}
  {σ : κ → ℝ} {q : ℕ} {U K : Set ℂ} {b₀ M : ℝ}

/-- **The zeros of 1 + Ψ_j as a list of points** (13b_precision.tex:76-80, 208-210): if the functions Ψ_j, j ∈ T, are holomorphic
without zeros on the open set U and p_j' = σ_jΨ_j'/(2πi qL Ψ_j) satisfies Re p_j' ≥ b₀ > 0, |p_j'| ≤ M there, with probability
tending to one, then the zeros of the functions 1 + Ψ_j in a compact subset K of U, counted with multiplicity, are at most C₂L
points, with probability tending to one. -/
theorem exists_zeros (T : Finset κ) (hσ : ∀ i, σ i * σ i = 1) (hq : 0 < q) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hb : 0 < b₀) (hP : ∀ᶠ a in likely ℙ, ∀ j ∈ T, PhaseOn U (σ j) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ j a)) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p : ∀ a, Fin (k a) → ℂ) (C₂ : ℝ), (∀ a i, p a i ∈ K ∧ ∃ j ∈ T, 1 + Ψ j a (p a i) = 0) ∧
      Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (Fin (k ⟨L, ω⟩)) : ℝ) ≤ C₂ * L}) atTop (𝓝 0) ∧
      (∀ᶠ a in likely ℙ, ∀ u ∈ K, (mul (p a) u : ℕ∞) = ∑ j ∈ T, analyticOrderAt (fun z => 1 + Ψ j a z) u) ∧
      ZerosIn ℙ (T : Set κ) Ψ K p := by
  classical
  choose k p h1 h2 using fun a : Σ L, Ω L => exists_list T fun j => {z ∈ K | 1 + Ψ j a z = 0}
  obtain ⟨C, hC, h3⟩ := exists_card hU hK hKU (le_max_right M 0)
  have hL := (likely_fst ℙ (X := fun L => L) tendsto_id).eventually_ge_atTop 1
  have h4 : ∀ᶠ a in likely ℙ, ∀ j ∈ T, {z ∈ K | 1 + Ψ j a z = 0}.Finite ∧
      ({z ∈ K | 1 + Ψ j a z = 0}.ncard : ℝ) ≤ C * ((q * a.1 : ℕ) + 1) := by
    filter_upwards [hP, hL] with a h5 h6 j hj
    exact h3 (σ j) _ b₀ _ (hσ j) (by exact_mod_cast Nat.mul_pos hq h6) hb ((h5 j hj).mono subset_rfl le_rfl (le_max_left _ _))
  have h5 : ∀ᶠ a in likely ℙ, ∀ u ∈ K, (mul (p a) u : ℕ∞) = ∑ j ∈ T, analyticOrderAt (fun z => 1 + Ψ j a z) u := by
    filter_upwards [hP, h4] with a h6 h7 u hu
    rw [(h2 a fun j hj => (h7 j hj).1).2 u, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have h8 := h6 j hj
    have hn := hU.mem_nhds (hKU hu)
    by_cases h9 : 1 + Ψ j a u = 0
    · rw [ite_eq_left ⟨hu, h9⟩]
      refine (zero_simple hU h8.hol (hKU hu) h9 (σ := σ j) (N := ((q * a.1 : ℕ) : ℝ)) fun h10 => ?_).symm
      have h11 := h8.low u (hKU hu)
      rw [h10, Complex.zero_re] at h11
      linarith
    · rw [ite_eq_right fun h10 => h9 h10.2]
      exact ((analyticAt_const.fun_add (h8.hol.analyticAt hn)).analyticOrderAt_eq_zero.2 h9).symm
  refine ⟨k, p, T.card * C * (q + 1), fun a i => ?_, ?_, h5, ?_⟩
  · obtain ⟨j, hj, h6⟩ := h1 a i
    exact ⟨h6.1, j, hj, h6.2⟩
  · change ∀ᶠ a in likely ℙ, (Fintype.card (Fin (k a)) : ℝ) ≤ T.card * C * (q + 1) * a.1
    filter_upwards [h4, hL] with a h6 h7
    have h8 : (1:ℝ) ≤ a.1 := by exact_mod_cast h7
    rw [Fintype.card_fin]
    calc (k a : ℝ) ≤ ∑ j ∈ T, ({z ∈ K | 1 + Ψ j a z = 0}.ncard : ℝ) := by exact_mod_cast (h2 a fun j hj => (h6 j hj).1).1
      _ ≤ ∑ j ∈ T, C * ((q * a.1 : ℕ) + 1) := Finset.sum_le_sum fun j hj => (h6 j hj).2
      _ = T.card * C * (q * a.1 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ T.card * C * ((q + 1) * a.1) := by gcongr; linarith
      _ = _ := by ring
  · filter_upwards [h5, hP] with a h6 h7 j hj z hz h8
    by_contra h9
    push Not at h9
    refine ne_zero_of_mul (analyticAt_const.fun_add ((h7 j hj).hol.analyticAt (hU.mem_nhds (hKU hz)))) ?_ h9 h8
    rw [h6 z hz]
    exact Finset.single_le_sum (f := fun j => analyticOrderAt (fun z => 1 + Ψ j a z) z) (fun _ _ => zero_le) hj

/-- **(6.2)** (13b_precision.tex:81-85) from the lower bound of Re p_U' on an open neighbourhood U of the compact set K:
with probability tending to one |1 + Ψ_j(w)| ≥ c₃ δ max(1,|Ψ_j(w)|), c₃ = min(1,b₀)/3, for 0 < δ < L^{-2} and all w in K at
distance at least δ from the zeros of 1 + Ψ_j in U. -/
theorem separate_of {T : Set κ} (hσ : ∀ i, σ i * σ i = 1) (hq : 0 < q) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hb : 0 < b₀) (hP : ∀ᶠ a in likely ℙ, ∀ j ∈ T, PhaseOn U (σ j) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ j a)) :
    Separate ℙ T Ψ U K (min 1 b₀ / 3) := by
  obtain ⟨δ₀, h1, h2⟩ := hK.exists_thickening_subset_open hU hKU
  have h3 : Tendsto (fun L : ℕ => ((L:ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hL := (likely_fst ℙ (X := fun L => L) tendsto_id).eventually_ge_atTop 1
  filter_upwards [hP, (likely_fst ℙ h3).eventually_lt_const h1, hL] with a h4 h5 h6 j hj δ hδ hδ' w hw hz
  have hs : ball w δ ⊆ U :=
    ((ball_subset_ball (hδ'.trans h5).le).trans (ball_subset_thickening hw δ₀)).trans h2
  have H := h4 j hj
  have h7 : (1:ℝ) ≤ a.1 := by exact_mod_cast h6
  have h8 : (1:ℝ) ≤ ((q * a.1 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hq h6
  have h9 := fus_away (hσ j) (zero_lt_one.trans_le h8) hb hδ (H.hol.mono hs) (fun z hz => H.ne z (hs hz))
    (fun z hz => H.low z (hs hz)) fun z hz' h10 => by
      have h11 := hz z (hs hz') h10
      rw [mem_ball, dist_comm] at hz'
      linarith
  have h10 : δ ≤ 1 := hδ'.le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h7))
  have h11 : min 1 b₀ * δ ≤ min 1 (((q * a.1 : ℕ) : ℝ) * b₀ * δ) := by
    refine le_min ?_ ?_
    · calc min 1 b₀ * δ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) h10 hδ.le zero_le_one
        _ = 1 := one_mul 1
    · refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hδ.le
      nlinarith
  have h12 := mul_le_mul_of_nonneg_right h11 (zero_le_one.trans (le_max_left 1 ‖Ψ j a w‖))
  linarith

#print axioms fus_away
#print axioms zeros_ball
#print axioms exists_zeros
#print axioms separate_of
end XXZ.AnnalsGibbs.TBA.Trunc
end
