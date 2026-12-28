import Bridge.PairAxisRational
import Bridge.StepsColFirst
import Bridge.StepsColResp
import AnnalsGibbs.ClaudeTBATayD

/-!
The logarithm of Tr W^L near zero displacements (05_column.tex:43-47): "For its analytic branch Λ the strict spectral gap gives
L⁻¹ log Tr W^L = log Λ + O(e^{-γL}) locally, including fixed derivatives by Cauchy's estimate.  Continue both logarithms from
their real values at zero displacement."

`LogTrace M Λ U γ L₀ g` states this for a square matrix M(λ) and a function Λ(λ), λ in a finite-dimensional space.  The
neighbourhood U of 0, the rate γ > 0, the length L₀ ≥ 1 and the logarithms g_L of Tr M^L do not depend on the order of the
derivatives.

`log_trace` proves it if M is analytic at 0 and has an analytic eigenvector v with the eigenvalue Λ, Λ(0) > 0, and the powers of
M(0)/Λ(0) on the quotient by the line of v(0) tend to zero.  With B(λ) the matrix M(λ)/Λ(λ) on the quotient by the line of v(λ),
Tr M^L = Λ^L (1 + Tr B^L) and |Tr B^L| ≤ e^{-γL}/2 for all λ near 0 and all L ≥ L₀ (`trace_decay`), so that
g_L = L log Λ + log(1 + Tr B^L).  The derivatives follow from `fixed_orders`.  If Tr M(0)^L is real, then it is positive and
g_L(0) is its real logarithm (`LogTrace.value`).

The column W of (3.18) is `colM` of `StepsColTrace`, where Tr W^L is the trace over the chain of L sites in (3.18):

* `log_trace_thermal`: n temperature pairs at the displacements λ_i = 2[1]β_i, for every weight with [1] = s(η) ≠ 0 and real z;
* `log_trace_extra`: n temperature pairs and one extra pair, if its pass without the scalar line decays in the state at b = 0;
* `log_trace_isotropic`, `log_trace_easyAxis`, `log_trace_sinh`: Δ = 1, Δ = cosh t > 1 and Δ = cos t for every real t, where this
  decay is proved (Lemma 3.1); `log_trace_rows`: every row of the table for 0 < α ≤ 1/2.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set Metric
open scoped Topology Real Matrix

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open StringsIX
open Distinct.ColumnTrace

section general
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype J] [DecidableEq J]

/-- **L⁻¹ log Tr M(λ)^L = log Λ(λ) + O(e^{-γL}) near λ = 0, with the derivatives of every fixed order** (05_column.tex:43-47).

* U is open and connected and contains 0, γ > 0, L₀ ≥ 1; they do not depend on the order m in `bound`;
* `real`, `line`: Λ(0) is real and positive, and the principal logarithm of Λ is analytic on U, so that it is the continuation of
  the real number log Λ(0); Λ has no zero in U;
* `gap`: |Tr M^L/Λ^L - 1| ≤ e^{-γL}/2 on U for L ≥ L₀;
* `trace`: for L ≥ L₀, g_L is the logarithm of Tr M^L that is analytic on U and has at 0 the principal value log Tr M(0)^L;
* `bound`: for every m there is a constant C such that the m-th derivative of L⁻¹g_L - log Λ is at most Ce^{-γL} on U for all
  L ≥ L₀.  This is the norm of the m-th Fréchet derivative and contains all partial derivatives of order m. -/
structure LogTrace (M : E → Matrix J J ℂ) (Λ : E → ℂ) (U : Set E) (γ : ℝ) (L₀ : ℕ) (g : ℕ → E → ℂ) : Prop where
  isOpen : IsOpen U
  connected : IsPreconnected U
  zero : (0:E) ∈ U
  rate : 0 < γ
  first : 1 ≤ L₀
  real : ∃ r : ℝ, 0 < r ∧ Λ 0 = r
  line : AnalyticOnNhd ℂ (fun l => Complex.log (Λ l)) U ∧ ∀ l ∈ U, Λ l ≠ 0
  gap : ∀ L ≥ L₀, ∀ l ∈ U, ‖Matrix.trace (M l ^ L) / Λ l ^ L - 1‖ ≤ 1/2 * Real.exp (-γ * L)
  trace : ∀ L ≥ L₀, AnalyticOnNhd ℂ (g L) U ∧ (∀ l ∈ U, Complex.exp (g L l) = Matrix.trace (M l ^ L)) ∧
    g L 0 = Complex.log (Matrix.trace (M 0 ^ L))
  bound : ∀ m : ℕ, ∃ C : ℝ, ∀ L ≥ L₀, ∀ l ∈ U,
    ‖iteratedFDeriv ℂ m (fun l => g L l / L - Complex.log (Λ l)) l‖ ≤ C * Real.exp (-γ * L)

/-- **Cauchy's estimate for every order**: analytic functions h_L with |h_L| ≤ C w_L on a ball have m-th derivatives of the size
O(w_L) on every smaller ball, uniformly in L. -/
theorem fixed_orders [FiniteDimensional ℂ E] {h : ℕ → E → ℂ} {w : ℕ → ℝ} {r ρ C : ℝ} (hw : ∀ L, 0 < w L)
    (ha : ∀ L, DifferentiableOn ℂ (h L) (ball 0 r)) (hb : ∀ L, ∀ l ∈ ball 0 r, ‖h L l‖ ≤ C * w L) (hρ : ρ < r) (m : ℕ) :
    ∃ B : ℝ, ∀ L, ∀ l ∈ closedBall 0 ρ, ‖iteratedFDeriv ℂ m (h L) l‖ ≤ B * w L := by
  let f : E → ℕ → ℂ := fun l L => ((w L)⁻¹ : ℝ) * h L l
  have f1 : ∀ l, Continuous (f l) := fun l => continuous_of_discreteTopology
  have f2 : ∀ l ∈ ball 0 r, ∀ L, ‖f l L‖ ≤ C := fun l hl L => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hw L)).le, inv_mul_le_iff₀ (hw L), mul_comm]
    exact hb L l hl
  have hd : DifferentiableOn ℂ (fun l => Taylor.toB (f l)) (ball 0 r) := fun l hl => by
    obtain ⟨δ, hδ, hs⟩ := isOpen_iff.1 isOpen_ball l hl
    exact (Taylor.differentiableAt_toB hδ (fun _ _ => f1 _) (fun l' hl' => f2 l' (hs hl'))
      fun L => ((ha L).const_mul _).mono hs).differentiableWithinAt
  have hc : ∀ l ∈ ball 0 r, ContDiffAt ℂ m (fun l => Taylor.toB (f l)) l := fun l hl =>
    (Taylor.contDiffOn_of_differentiableOn isOpen_ball m hd).contDiffAt (isOpen_ball.mem_nhds hl)
  have hi : ContinuousOn (iteratedFDeriv ℂ m fun l => Taylor.toB (f l)) (closedBall 0 ρ) := fun l hl =>
    ((hc l (closedBall_subset_ball hρ hl)).iteratedFDeriv_right (m := 0) (i := m) (by simp)).continuousAt.continuousWithinAt
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:E) ρ).exists_bound_of_continuousOn hi
  refine ⟨B, fun L l hl => ?_⟩
  let V : BoundedContinuousFunction ℕ ℂ →L[ℂ] ℂ := ((w L : ℝ) : ℂ) • BoundedContinuousFunction.evalCLM ℂ L
  have hV : ‖V‖ ≤ w L := V.opNorm_le_bound (hw L).le fun φ => by
    change ‖((w L : ℝ) : ℂ) * φ L‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw L).le]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (hw L).le
  have e : h L =ᶠ[𝓝 l] V ∘ fun l => Taylor.toB (f l) := by
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hρ hl)] with l' hl'
    change _ = ((w L : ℝ) : ℂ) * Taylor.toB (f l') L
    rw [Taylor.toB_apply (f1 l') (f2 l' hl')]
    change _ = ((w L : ℝ) : ℂ) * (((w L)⁻¹ : ℝ) * h L l')
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hw L).ne', Complex.ofReal_one, one_mul]
  rw [(e.iteratedFDeriv (𝕜 := ℂ) m).self_of_nhds, V.iteratedFDeriv_comp_left (hc l (closedBall_subset_ball hρ hl)) le_rfl,
    mul_comm]
  exact (V.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul hV (hB l hl) (norm_nonneg _) (hw L).le)

/-- If the powers of B(0) tend to zero, then τ(B(λ)^L) decays exponentially in L, uniformly for λ near 0, for every continuous
linear functional τ. -/
theorem trace_decay {R : Type} [NormedRing R] [NormedAlgebra ℂ R] {τ : R →ₗ[ℂ] ℂ} (hτ : Continuous τ) {B : E → R}
    (hB : ContinuousAt B 0) (hd : Tendsto (fun k : ℕ => B 0 ^ k) atTop (𝓝 0)) :
    ∃ (γ : ℝ) (k : ℕ), 0 < γ ∧ ∀ᶠ l in 𝓝 (0:E), ∀ L ≥ k, ‖τ (B l ^ L)‖ ≤ 1/2 * Real.exp (-γ * L) := by
  have h1 : Tendsto (fun q : ℝ × E => ((Real.exp q.1 : ℝ) : ℂ) • B q.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 (B 0)) := by
    have h := (((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto 0).comp tendsto_fst).smul
      (hB.tendsto.comp (tendsto_snd (f := 𝓝 (0:ℝ))))
    simpa using h
  have h2 : ∀ᶠ p : (ℝ × E) × ℕ in (𝓝 0 ×ˢ 𝓝 0) ×ˢ atTop, ‖τ ((((Real.exp p.1.1 : ℝ) : ℂ) • B p.1.2) ^ p.2)‖ < 1/2 :=
    ((hτ.tendsto 0).comp (Projected.joint_power (h1.comp tendsto_fst) hd tendsto_snd)).norm.eventually
      (gt_mem_nhds (by rw [map_zero, norm_zero]; norm_num))
  obtain ⟨S, hS, N, hN, h3⟩ := eventually_prod_iff.1 h2
  obtain ⟨P, hP, V, hV, h4⟩ := eventually_prod_iff.1 hS
  obtain ⟨k, hk⟩ := eventually_atTop.1 hN
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨δ/2, k, half_pos hδ, hV.mono fun l hl L hL => ?_⟩
  have h6 := h3 (h4 (h5 (y := δ/2) (by rw [dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ)) hl)
    (hk L hL)
  rw [smul_pow, map_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_nat_mul] at h6
  rw [show -(δ/2) * (L:ℝ) = -(L * (δ/2)) by ring, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h6.le

open scoped Matrix.Norms.Operator in
/-- **The logarithm of Tr M(λ)^L for a matrix with a spectral gap** (05_column.tex:43-47): M(λ) is analytic at 0, v(λ) is an
analytic eigenvector with v(λ)_x = 1 and the eigenvalue Λ(λ), Λ(0) = r > 0, and the powers of M(0)/Λ(0) on the quotient by the
line of v(0) tend to zero. -/
theorem log_trace [FiniteDimensional ℂ E] {M : E → Matrix J J ℂ} {Λ : E → ℂ} {v : E → J → ℂ} {x : J} {r : ℝ}
    (hM : ∀ i j, AnalyticAt ℂ (fun l => M l i j) 0) (hΛ : AnalyticAt ℂ Λ 0) (hr : 0 < r) (h0 : Λ 0 = r)
    (hv : ∀ i, AnalyticAt ℂ (fun l => v l i) 0) (he : ∀ᶠ l in 𝓝 0, v l x = 1 ∧ M l *ᵥ v l = Λ l • v l)
    (hd : Tendsto (fun k : ℕ => Reduction.rest x (v 0) ((Λ 0)⁻¹ • M 0) ^ k) atTop (𝓝 0)) :
    ∃ U γ L₀ g, LogTrace M Λ U γ L₀ g := by
  have hs : Λ 0 ∈ Complex.slitPlane := by rw [h0]; exact Complex.ofReal_mem_slitPlane.2 hr
  have hn : Λ 0 ≠ 0 := Complex.slitPlane_ne_zero hs
  let B : E → Matrix J J ℂ := fun l => Reduction.rest x (v l) ((Λ l)⁻¹ • M l)
  let T : ℕ → E → ℂ := fun L l => Matrix.trace (B l ^ L)
  have hB : ∀ i j, AnalyticAt ℂ (fun l => B l i j) 0 := fun i j =>
    ((hΛ.inv hn).mul (hM i j)).sub ((hv i).mul ((hΛ.inv hn).mul (hM x j)))
  obtain ⟨γ, k, hγ, hT⟩ := trace_decay (τ := Matrix.traceLinearMap J ℂ ℂ) continuous_id.matrix_trace (B := B)
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hB i j).continuousAt) hd
  have hB' : ∀ᶠ l in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun l => B l i j) l :=
    eventually_all.2 fun i => eventually_all.2 fun j => (hB i j).eventually_analyticAt
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hT.and (hB'.and (hΛ.eventually_analyticAt.and ((hΛ.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hs)).and he))))
  have t0 : ∀ l ∈ ball (0:E) R, Λ l ≠ 0 := fun l hl => Complex.slitPlane_ne_zero (h l hl).2.2.2.1
  have t1 : ∀ L ≥ k+1, ∀ l ∈ ball (0:E) R, ‖T L l‖ ≤ 1/2 * Real.exp (-γ * L) := fun L hL l hl =>
    (h l hl).1 L (by omega)
  have t2 : ∀ L ≥ k+1, ∀ l ∈ ball (0:E) R, ‖T L l‖ ≤ 1/2 := fun L hL l hl => (t1 L hL l hl).trans
    (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.2 (by have : (0:ℝ) ≤ L := L.cast_nonneg; nlinarith)))
  have t3 : ∀ L ≥ k+1, ∀ l ∈ ball (0:E) R, 1 + T L l ∈ Complex.slitPlane := fun L hL l hl =>
    Complex.mem_slitPlane_of_norm_lt_one ((t2 L hL l hl).trans_lt (by norm_num))
  have t4 : ∀ L ≥ k+1, ∀ l ∈ ball (0:E) R, AnalyticAt ℂ (fun l => Complex.log (1 + T L l)) l := fun L hL l hl => by
    have h1 := PairAxis.trace_analytic (A := B) (h l hl).2.1 1 L
    simp only [Matrix.mul_one] at h1
    exact (analyticAt_const.add h1).clog (t3 L hL l hl)
  have t5 : ∀ L ≥ k+1, ∀ l ∈ ball (0:E) R, Matrix.trace (M l ^ L) = Λ l ^ L * (1 + T L l) := fun L hL l hl => by
    obtain ⟨-, -, -, -, h2, h3⟩ := h l hl
    have h5 := Reduction.splitting (A := (Λ l)⁻¹ • M l) (D := 1) (a := 1) (b := 1) h2
      (by rw [Matrix.smul_mulVec, h3, smul_smul, inv_mul_cancel₀ (t0 l hl)]) (by rw [Matrix.one_mulVec, one_smul])
      (by omega : 0 < L)
    rw [Matrix.mul_one, Matrix.mul_one, one_pow, one_mul, smul_pow, Matrix.trace_smul, smul_eq_mul, inv_pow,
      inv_mul_eq_iff_eq_mul₀ (pow_ne_zero L (t0 l hl))] at h5
    exact h5
  have hU : ball (0:E) (R/2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  refine ⟨ball 0 (R/2), γ, k+1, fun L l => L * Complex.log (Λ l) + Complex.log (1 + T L l), isOpen_ball,
    (convex_ball (0:E) (R/2)).isPreconnected, mem_ball_self (by linarith), hγ, by omega, ⟨r, hr, h0⟩,
    ⟨fun l hl => ?_, fun l hl => t0 l (hU hl)⟩, fun L hL l hl => ?_, fun L hL => ⟨fun l hl => ?_, fun l hl => ?_, ?_⟩,
    fun m => ?_⟩
  · exact (h l (hU hl)).2.2.1.clog (h l (hU hl)).2.2.2.1
  · rw [t5 L hL l (hU hl), mul_div_cancel_left₀ _ (pow_ne_zero L (t0 l (hU hl))), add_sub_cancel_left]
    exact t1 L hL l (hU hl)
  · exact (analyticAt_const.mul ((h l (hU hl)).2.2.1.clog (h l (hU hl)).2.2.2.1)).add (t4 L hL l (hU hl))
  · rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log (t0 l (hU hl)),
      Complex.exp_log (Complex.slitPlane_ne_zero (t3 L hL l (hU hl))), t5 L hL l (hU hl)]
  · have h1 : (0:E) ∈ ball (0:E) R := mem_ball_self hR
    rw [t5 L hL 0 h1, h0, ← Complex.ofReal_pow,
      Complex.log_ofReal_mul (pow_pos hr L) (Complex.slitPlane_ne_zero (t3 L hL 0 h1)), Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_log hr.le, Complex.ofReal_natCast]
  · obtain ⟨D, hD⟩ := fixed_orders (E := E) (h := fun j l => Complex.log (1 + T (k+1+j) l) * ((k+1+j : ℕ) : ℂ)⁻¹)
      (w := fun j => Real.exp (-γ * (k+1+j : ℕ))) (r := R) (ρ := R/2) (C := 3/2 * (1/2)) (fun _ => Real.exp_pos _)
      (fun j l hl => ((t4 (k+1+j) (by omega) l hl).differentiableAt.mul_const _).differentiableWithinAt)
      (fun j l hl => by
        have h1 : (1:ℝ) ≤ ((k+1+j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k+1+j)
        rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_mul_inv, mul_assoc]
        exact (div_le_self (norm_nonneg _) h1).trans ((Complex.norm_log_one_add_half_le_self (t2 (k+1+j) (by omega) l hl)).trans
          (mul_le_mul_of_nonneg_left (t1 (k+1+j) (by omega) l hl) (by norm_num)))) (by linarith) m
    refine ⟨D, fun L hL l hl => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, L = k+1+j := ⟨L - (k+1), by omega⟩
    have h2 : (fun l => (((k+1+j : ℕ) : ℂ) * Complex.log (Λ l) + Complex.log (1 + T (k+1+j) l)) / ((k+1+j : ℕ) : ℂ) -
        Complex.log (Λ l)) = fun l => Complex.log (1 + T (k+1+j) l) * ((k+1+j : ℕ) : ℂ)⁻¹ := by
      funext l
      rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by omega)), add_sub_cancel_left, div_eq_mul_inv]
    rw [h2]
    exact hD j l (ball_subset_closedBall hl)

/-- If Tr M(0)^L is real, then it is positive, and g_L(0) is its real logarithm. -/
theorem LogTrace.value {M : E → Matrix J J ℂ} {Λ : E → ℂ} {U : Set E} {γ : ℝ} {L₀ : ℕ} {g : ℕ → E → ℂ}
    (H : LogTrace M Λ U γ L₀ g) {L : ℕ} (hL : L₀ ≤ L) (h : (Matrix.trace (M 0 ^ L)).im = 0) :
    ∃ t : ℝ, 0 < t ∧ Matrix.trace (M 0 ^ L) = t ∧ g L 0 = Real.log t := by
  obtain ⟨r, hr, h0⟩ := H.real
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Matrix.trace (M 0 ^ L) = t := ⟨_, Complex.ext rfl (by rw [h, Complex.ofReal_im])⟩
  have h1 := H.gap L hL 0 H.zero
  rw [ht, h0, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at h1
  have h2 : Real.exp (-γ * L) ≤ 1 := Real.exp_le_one_iff.2 (by have := H.rate; have : (0:ℝ) ≤ L := L.cast_nonneg; nlinarith)
  have h3 : 0 < t / r ^ L := by have := (abs_le.1 h1).1; linarith
  have h4 : 0 < t := (div_pos_iff_of_pos_right (pow_pos hr L)).1 h3
  exact ⟨t, h4, ht, by rw [(H.trace L hL).2.2, ht, Complex.ofReal_log h4.le]⟩

/-- The statement depends on M only through the traces of its powers. -/
theorem LogTrace.congr {I : Type} [Fintype I] [DecidableEq I] {M : E → Matrix J J ℂ} {M' : E → Matrix I I ℂ} {Λ : E → ℂ}
    {U : Set E} {γ : ℝ} {L₀ : ℕ} {g : ℕ → E → ℂ} (H : LogTrace M Λ U γ L₀ g)
    (h : ∀ (L : ℕ) l, Matrix.trace (M' l ^ L) = Matrix.trace (M l ^ L)) : LogTrace M' Λ U γ L₀ g :=
  { H with gap := fun L hL => by simpa only [h] using H.gap L hL
           trace := fun L hL => by simpa only [h] using H.trace L hL }

end general

/-! ### Temperature pairs -/
section thermal
open Distinct Distinct.ColumnTrace.Charge.Grid
variable {W : Q.Weights}

/-- The powers of the column with n temperature pairs have the same traces as those of the operator `columnMatrix` of StringsIX,
divided by the scalars of the pairs. -/
theorem trace_thermal (W : Q.Weights) (z : ℝ) {n : ℕ} (L : ℕ) (b : Variables n) :
    Matrix.trace (colM W (fun _ : Fin n => 1) z (fun _ => 0) (fun i => 2 * W.s W.η * b i) ^ L) =
      Matrix.trace (((gFactor W 2 0)⁻¹ ^ n • columnMatrix W z 1 0 b) ^ L) := by
  rw [← column_trace_thermal, weightN_eq, smul_pow, Matrix.trace_smul, smul_eq_mul, ← basic_exchange]
  simp only [passP_basic]
  rfl

/-- **L⁻¹ log Tr W^L = log Λ + O(e^{-γL}) for n temperature pairs** (05_column.tex:43-47), in the variables β with the
displacements λ_i = 2[1]β_i, [1] = s(η) ≠ 0, for every weight s of the model, every n and every real z.  Λ is `leading`, the
analytic continuation of the leading eigenvalue 2cosh(z/2) from β = 0. -/
theorem log_trace_thermal (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    ∃ U γ L₀ g, LogTrace (fun β : Variables n => colM W (fun _ : Fin n => 1) z (fun _ => 0) fun i => 2 * W.s W.η * β i)
        (Cumulant.leading hW hw z n) U γ L₀ g := by
  obtain ⟨hx, hv, -⟩ := thermal_spec hW hw z n
  obtain ⟨U, γ, L₀, g, h⟩ := log_trace (M := fun b : Variables n => (gFactor W 2 0)⁻¹ ^ n • columnMatrix W z 1 0 b)
    (Λ := Cumulant.leading hW hw z n) (v := (thermal hW hw z n).w) (x := (thermal hW hw z n).x) (r := Cumulant.spinSum z)
    (fun i j => analyticAt_const.mul (analytic_operator W z 1 0 i j)) (Cumulant.leading_analytic hW hw z n)
    (Cumulant.spinSum_pos z) (Cumulant.leading_zero hW hw z n) (thermal hW hw z n).analytic
    (by
      filter_upwards [(thermal hW hw z n).line, (thermal hW hw z n).eigen hW hw] with b hb hb'
      refine ⟨hb.normalized, ?_⟩
      rw [Matrix.smul_mulVec, apply_operator]
      exact (congrArg _ (hb' 1 0)).trans (smul_smul _ _ _))
    (by
      have h0 : ∀ c : ℂ,
          Reduction.rest (Singlet.canonical n) Singlet.amplitude (c • columnMatrix W z 1 0 (0 : Variables n)) = 0 := fun c => by
          have h1 : ∀ (x : Singlet.State n) (v : Singlet.State n → ℂ) (A : Matrix (Singlet.State n) (Singlet.State n) ℂ),
              Reduction.rest x v (c • A) = c • Reduction.rest x v A := fun x v A => by
            ext i j
            change c * _ - _ * (c * _) = c * (_ - _ * _)
            ring
          rw [h1, operator_rank, smul_zero]
      rw [hx, hv, smul_smul, h0]
      exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk => (zero_pow (by omega)).symm⟩))
  exact ⟨U, γ, L₀, g, h.congr (trace_thermal W z)⟩
end thermal

/-! ### Temperature pairs and one extra pair -/
section extra
open StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace.Charge.Grid
open AxisPair AxPass PairAxis PairCol
open Step61.Site.Fusion.Spin.MetricForm (Line.phase Line.anisotropy Line.point)
open Product (PassNorm.Admissible)
variable {W : Q.Weights} {n m : ℕ} {z : ℝ} {u : ℂ}

/-- The entries of the column are analytic in the displacements. -/
theorem colM_entry (hW : Physical W) {N : ℕ} (d : Fin N → ℕ) (z : ℝ) (ζ : Variables N)
    (q r : Config (Expansion.multiplicity d)) :
    AnalyticAt ℂ (fun l => colM W d z ζ l q r) 0 := by
  have h := colF_analytic W.s d (weight_analytic hW) W.η z ζ 0 (Pi.single r 1)
  exact analyticAt_pi_iff.1 (AnalyticAt.comp (x := 0)
    (f := fun l : Variables N => (l, (Pi.single r 1 : Expansion.Vector (Expansion.multiplicity d)))) h
    (analyticAt_id.prod analyticAt_const)) q

/-- At zero displacements the powers of W/(2cosh(z/2)) on the quotient by the line of the scalar vectors tend to zero
(05_column.tex:37-42), if the pass of the extra pair decays in the state at b = 0. -/
theorem colM_rest (hW : Physical W) (hw : W.s W.η ≠ 0) (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0)
    (hg : W.s (AxisPair.par W m u) * W.s (AxisPair.par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0) {Δ : ℝ}
    (hD : Decays (localF W.s m W.η (AxisPair.par W m u)) (lineF W.s m W.η) (dualF W.s m W.η) z Δ) (n : ℕ) :
    Tendsto (fun k : ℕ => Reduction.rest (distinguished (Extra.size n m)) (tensorF W.s (Extra.size n m) W.η)
      ((character z)⁻¹ • colM W (Extra.size n m) z (Extra.center n u) 0) ^ k) atTop (𝓝 0) := by
  have h := gridA_decay hW hw (pair_laws hW hr hg) (lineF_top W.s m W.η) hD n
  have e : Reduction.rest (distinguished (Extra.size n m)) (tensorF W.s (Extra.size n m) W.η)
      ((character z)⁻¹ • colM W (Extra.size n m) z (Extra.center n u) 0) =
      (Reduction.rest (topA (0, Fin.last m) n) (refA (lineF W.s m W.η) n)
        (normA W z (localF W.s m W.η (AxisPair.par W m u)) n)).submatrix index.symm index.symm := by
    ext i j
    obtain ⟨i, rfl⟩ := (index (m := m) (n := n)).surjective i
    obtain ⟨j, rfl⟩ := (index (m := m) (n := n)).surjective j
    have h1 := quotient_grid (z := z) (u := u) hw (Pi.single (index j) 1) i
    have h2 : (fun r => (Pi.single (index j) 1 : Expansion.Vector (Expansion.multiplicity (Extra.size n m))) (index r)) =
        Pi.single j 1 := funext fun r => by simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]
    rw [h2, Matrix.mulVec_single_one] at h1
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine Eq.trans ?_ h1
    change (character z)⁻¹ * _ - _ * ((character z)⁻¹ * _) = (character z)⁻¹ * (_ - _ * _)
    simp only [colM, Matrix.of_apply]
    ring
  rw [e]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [rename_pow]
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h _) _

/-- **L⁻¹ log Tr W^L = log Λ + O(e^{-γL}) for n temperature pairs and one extra pair** of dimension m + 1 with the centre u
(05_column.tex:43-47), in the displacements (λ_1, …, λ_n, λ) of the pairs, for every weight, if [k] ≠ 0 for 1 ≤ k ≤ m, the scalar
of the extra pair is not zero, and its pass without the scalar line decays exponentially in the state at b = 0.  The leading
eigenvalue 2cosh(z/2) has an analytic continuation Λ, and the statement holds for every such Λ. -/
theorem log_trace_extra (hW : Physical W) (hw : W.s W.η ≠ 0) (hr : ∀ j, j < m → W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0)
    (hg : W.s (AxisPair.par W m u) * W.s (AxisPair.par W m u + ((m+1:ℕ):ℂ)*W.η) ≠ 0) {Δ : ℝ}
    (hD : Decays (localF W.s m W.η (AxisPair.par W m u)) (lineF W.s m W.η) (dualF W.s m W.η) z Δ) (n : ℕ) :
    Nonempty (PairLine W n m z u) ∧ ∀ A : PairLine W n m z u,
      ∃ U γ L₀ g, LogTrace (colM W (Extra.size n m) z (Extra.center n u)) A.value U γ L₀ g := by
  refine ⟨exists_pairLine hW hw hr hg (simplePair_of_decay hW hw hr hg hD) n, fun A => ?_⟩
  have h0 := A.value_zero hW hw hr hg
  refine log_trace (v := A.w) (x := distinguished (Extra.size n m)) (r := 2 * Real.cosh (z/2))
    (colM_entry hW _ z _) (A.value_analytic hW) (by positivity) (by rw [h0, character]; push_cast; rfl)
    (analyticAt_pi_iff.1 A.analytic) (A.simple.mono fun l h => ⟨h.normalized, ?_⟩) ?_
  · rw [colM_mulVec]; exact h.eigen
  · rw [h0, A.init]; exact colM_rest hW hw hr hg hD n

/-- **The same at Δ = 1** for every dimension k + 1 ≥ 2, every centre u with |Im u| < 1, Re u ≠ 0, every n and every real z. -/
theorem log_trace_isotropic {k : ℕ} (hk : 1 ≤ k) (hy : |u.im| < 1) (hx : u.re ≠ 0) (z : ℝ) (n : ℕ) :
    Nonempty (PairLine Q.rational n k z u) ∧ ∀ A : PairLine Q.rational n k z u,
      ∃ U γ L₀ g, LogTrace (colM Q.rational (Extra.size n k) z (Extra.center n u)) A.value U γ L₀ g := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M+1 := ⟨k-1, by omega⟩
  exact log_trace_extra Physical.linear Complex.I_ne_zero (rational_nodes M) (rational_scalar M hx)
    (rational_decays M hy hx z 0) n

/-- **The same for Δ = cosh t > 1**, for every dimension k + 1 ≥ 2 and every centre u with |Im u| < t, sin(Re u/2) ≠ 0. -/
theorem log_trace_easyAxis {t : ℝ} {k : ℕ} (hk : 1 ≤ k) (hy : |u.im| < t) (hx : Real.sin (u.re/2) ≠ 0) (z : ℝ) (n : ℕ) :
    Nonempty (PairLine (Q.trigonometric t) n k z u) ∧ ∀ A : PairLine (Q.trigonometric t) n k z u,
      ∃ U γ L₀ g, LogTrace (colM (Q.trigonometric t) (Extra.size n k) z (Extra.center n u)) A.value U γ L₀ g := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M+1 := ⟨k-1, by omega⟩
  have ht := (abs_nonneg _).trans_lt hy
  exact log_trace_extra (Physical.sin t) (sine_eta ht) (sine_nodes ht M) (sine_scalar t M hx) (sine_decays hy hx z 0) n

/-- **The same for Δ = cos t, t real**, for every dimension D = M + 2 with a strict phase φ ∈ {0, π} and every centre
u = x + i(φ + y) in the strip of that phase, x ≠ 0 (`PassNorm.Admissible`, (3.8)). -/
theorem log_trace_sinh {M : ℕ} {t : ℝ} {phaseBit : Bool} (hu : u.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (u.im - Line.phase phaseBit)) (z : ℝ) (n : ℕ) :
    Nonempty (PairLine (Q.hyperbolic t) n (M+1) z u) ∧ ∀ A : PairLine (Q.hyperbolic t) n (M+1) z u,
      ∃ U γ L₀ g, LogTrace (colM (Q.hyperbolic t) (Extra.size n (M+1)) z (Extra.center n u)) A.value U γ L₀ g := by
  have hp := PairCol.interior_of (eta_sinh t) ha
  exact log_trace_extra (Physical.sinh t) (eta_sinh_ne hp) (nodes_sinh_ne hp) (scalar_sinh t phaseBit hu)
    (sinh_decays hu ha z 0) n

/-- **The same for the rows of the table**: Δ = cos πα with 0 < α ≤ 1/2, α rational or irrational, every row k ≥ 1 with its
dimension D_k and its phase φ_{D_k}, and the centre x₀ + iφ_{D_k}, x₀ ≠ 0. -/
theorem log_trace_rows {α x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ Plane.len α) (hx : x₀ ≠ 0)
    (z : ℝ) (n : ℕ) :
    Nonempty (PairLine (Q.hyperbolic (π*α)) n (Inv.dimR α k - 1) z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)) ∧
    ∀ A : PairLine (Q.hyperbolic (π*α)) n (Inv.dimR α k - 1) z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I),
      ∃ U γ L₀ g, LogTrace (colM (Q.hyperbolic (π*α)) (Extra.size n (Inv.dimR α k - 1)) z
          (Extra.center n (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I))) A.value U γ L₀ g := by
  obtain ⟨M, hM, -, -⟩ := row_conditions h0 h1 hk hk2
  have hA := (Plane.isLen_len h0 h1).adm hk hk2
  obtain ⟨j, hj⟩ := phase_parity α k
  have hb : Plane.phD α k = Line.phase (parityD α k) + 2 * π * j := by rw [(Inv.centre_eq α k).1, hj]; ring
  have h2 := admissible_row hA hk le_rfl (M := M) hM.symm hb (y := 0)
    (by rw [abs_zero]; have := (hA.inv k le_rfl).c_pos; positivity)
  rw [hM, show M + 2 - 1 = M + 1 from rfl]
  exact log_trace_sinh (phaseBit := parityD α k) (by simpa using hx) (by simpa using h2) z n
end extra

#print axioms log_trace
#print axioms log_trace_thermal
#print axioms log_trace_extra
#print axioms log_trace_isotropic
#print axioms log_trace_easyAxis
#print axioms log_trace_sinh
#print axioms log_trace_rows
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
