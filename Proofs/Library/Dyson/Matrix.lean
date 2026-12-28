/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore

Adapted for the XXZ Gibbs operator and Lean 4.36.0.
Source: https://github.com/zblore/csd-lean4/blob/42689c81faaad91b2959c4e0bbcb4780b7ec0cef/CsdLean4/Mathlib/Analysis/Matrix/DysonSeries.lean
Changes are recorded in README.md.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.NoncommRing

/-! Duhamel's formula and the Dyson series for finite complex matrices. -/

open scoped Matrix.Norms.L2Operator Matrix Nat Topology
open NormedSpace MeasureTheory intervalIntegral Filter

namespace XXZ.AnnalsGibbs.Original.Dyson

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Successive terms in the interaction picture. -/
noncomputable def dysonTerm (A B : Matrix m m ℂ) : ℕ → ℝ → Matrix m m ℂ
  | 0 => fun t => exp (t • A)
  | n + 1 => fun t => exp (t • A) * ∫ s in (0 : ℝ)..t, exp ((-s) • A) * B * dysonTerm A B n s

theorem dysonTerm_zero (A B : Matrix m m ℂ) (t : ℝ) : dysonTerm A B 0 t = exp (t • A) :=
  rfl

theorem dysonTerm_succ (A B : Matrix m m ℂ) (n : ℕ) (t : ℝ) :
    dysonTerm A B (n + 1) t
      = exp (t • A) * ∫ s in (0 : ℝ)..t, exp ((-s) • A) * B * dysonTerm A B n s :=
  rfl

theorem continuous_exp_smul (A : Matrix m m ℂ) : Continuous fun t : ℝ => exp (t • A) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const A t).continuousAt

theorem continuous_exp_neg_smul (A : Matrix m m ℂ) : Continuous fun t : ℝ => exp ((-t) • A) :=
  (continuous_exp_smul A).comp continuous_neg

/-- Each Dyson term is continuous in time. -/
theorem continuous_dysonTerm (A B : Matrix m m ℂ) (n : ℕ) : Continuous (dysonTerm A B n) := by
  induction n with
  | zero => exact continuous_exp_smul A
  | succ n ih =>
    refine (continuous_exp_smul A).mul ?_
    exact intervalIntegral.continuous_primitive
      (fun a b =>
        (((continuous_exp_neg_smul A).mul continuous_const).mul ih).intervalIntegrable a b) 0

/-! ### The Duhamel identity and the remainder -/

/-- The interpolant `s ↦ exp (−s A) · exp (s (A + B))` has derivative
`exp (−s A) · B · exp (s (A + B))`. -/
theorem hasDerivAt_exp_neg_smul_mul_exp_smul_add (A B : Matrix m m ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((-u) • A) * exp (u • (A + B)))
      (exp ((-s) • A) * B * exp (s • (A + B))) s := by
  have h1 : HasDerivAt (fun u : ℝ => exp ((-u) • A)) ((-1 : ℝ) • (exp ((-s) • A) * A)) s :=
    (hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_neg s)
  have h2 := hasDerivAt_exp_smul_const' (A + B) s
  have hmul := h1.mul h2
  have hD : (-1 : ℝ) • (exp ((-s) • A) * A) * exp (s • (A + B))
        + exp ((-s) • A) * ((A + B) * exp (s • (A + B)))
      = exp ((-s) • A) * B * exp (s • (A + B)) := by
    rw [neg_one_smul]
    noncomm_ring
  exact hD ▸ hmul

/-- **The Duhamel identity.**
`exp (t (A + B)) − exp (t A) = exp (t A) · ∫₀ᵗ exp (−s A) · B · exp (s (A + B)) ds`. -/
theorem exp_add_sub_exp_eq (A B : Matrix m m ℂ) (t : ℝ) :
    exp (t • (A + B)) - exp (t • A)
      = exp (t • A) * ∫ s in (0 : ℝ)..t, exp ((-s) • A) * B * exp (s • (A + B)) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_exp_neg_smul_mul_exp_smul_add A B s)
    ((((continuous_exp_neg_smul A).mul continuous_const).mul
      (continuous_exp_smul (A + B))).intervalIntegrable 0 t)
  have hcancel : exp (t • A) * exp ((-t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, exp_zero]
  rw [hftc]
  simp only [neg_zero, zero_smul, exp_zero, one_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hcancel, one_mul]

/-- The remainder after `n` terms: `Rₙ(t) = exp (t (A + B)) − ∑_{k < n} Dₖ(t)`. -/
noncomputable def dysonRemainder (A B : Matrix m m ℂ) (n : ℕ) (t : ℝ) : Matrix m m ℂ :=
  exp (t • (A + B)) - ∑ k ∈ Finset.range n, dysonTerm A B k t

theorem dysonRemainder_zero (A B : Matrix m m ℂ) (t : ℝ) :
    dysonRemainder A B 0 t = exp (t • (A + B)) := by
  simp [dysonRemainder]

/-- The remainder is continuous in time. -/
theorem continuous_dysonRemainder (A B : Matrix m m ℂ) (n : ℕ) :
    Continuous (dysonRemainder A B n) :=
  (continuous_exp_smul (A + B)).sub (continuous_finsetSum _ fun k _ => continuous_dysonTerm A B k)

/-- **The remainder obeys the Volterra recursion of the terms**:
`Rₙ₊₁(t) = exp (t A) · ∫₀ᵗ exp (−s A) · B · Rₙ(s) ds`. -/
theorem dysonRemainder_succ (A B : Matrix m m ℂ) (n : ℕ) (t : ℝ) :
    dysonRemainder A B (n + 1) t
      = exp (t • A) * ∫ s in (0 : ℝ)..t, exp ((-s) • A) * B * dysonRemainder A B n s := by
  induction n generalizing t with
  | zero =>
    simp only [dysonRemainder, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      dysonTerm_zero, sub_zero]
    exact exp_add_sub_exp_eq A B t
  | succ n ih =>
    have hsplit : dysonRemainder A B (n + 2) t
        = dysonRemainder A B (n + 1) t - dysonTerm A B (n + 1) t := by
      simp only [dysonRemainder, Finset.sum_range_succ]
      abel
    have hR : ∀ s, dysonRemainder A B (n + 1) s
        = dysonRemainder A B n s - dysonTerm A B n s := by
      intro s
      simp only [dysonRemainder, Finset.sum_range_succ]
      abel
    have hc₁ : Continuous fun s : ℝ => exp ((-s) • A) * B * dysonRemainder A B n s :=
      ((continuous_exp_neg_smul A).mul continuous_const).mul (continuous_dysonRemainder A B n)
    have hc₂ : Continuous fun s : ℝ => exp ((-s) • A) * B * dysonTerm A B n s :=
      ((continuous_exp_neg_smul A).mul continuous_const).mul (continuous_dysonTerm A B n)
    rw [hsplit, ih, dysonTerm_succ, ← Matrix.mul_sub,
      ← intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _)]
    congr 2
    funext s
    rw [hR s, Matrix.mul_sub]

/-! ### The Volterra integral and exponential growth -/

/-- Bringing the free factor inside the integral replaces the two free
exponentials by one exponential over the interval of length t − s. -/
theorem exp_mul_intervalIntegral (A B : Matrix m m ℂ) {u : ℝ → Matrix m m ℂ}
    (hu : Continuous u) (t : ℝ) :
    exp (t • A) * (∫ s in (0 : ℝ)..t, exp ((-s) • A) * B * u s) =
      ∫ s in (0 : ℝ)..t, exp ((t-s) • A) * B * u s := by
  have hc : Continuous fun s : ℝ => exp ((-s) • A) * B * u s :=
    ((continuous_exp_neg_smul A).mul continuous_const).mul hu
  calc
    _ = ∫ s in (0 : ℝ)..t, exp (t • A) * (exp ((-s) • A) * B * u s) :=
      ((ContinuousLinearMap.mul ℝ _ (exp (t • A))).intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 t)).symm
    _ = _ := by
      congr 1
      funext s
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
        (((Commute.refl A).smul_left t).smul_right (-s)), ← add_smul, sub_eq_add_neg]

theorem duhamel (A B : Matrix m m ℂ) (t : ℝ) :
    exp (t • (A + B)) - exp (t • A) =
      ∫ s in (0 : ℝ)..t, exp ((t-s) • A) * B * exp (s • (A+B)) :=
  (exp_add_sub_exp_eq A B t).trans (exp_mul_intervalIntegral A B (continuous_exp_smul _) t)

theorem dysonTerm_succ_integral (A B : Matrix m m ℂ) (n : ℕ) (t : ℝ) :
    dysonTerm A B (n + 1) t =
      ∫ s in (0 : ℝ)..t, exp ((t-s) • A) * B * dysonTerm A B n s :=
  exp_mul_intervalIntegral A B (continuous_dysonTerm A B n) t

theorem dysonRemainder_succ_integral (A B : Matrix m m ℂ) (n : ℕ) (t : ℝ) :
    dysonRemainder A B (n + 1) t =
      ∫ s in (0 : ℝ)..t, exp ((t-s) • A) * B * dysonRemainder A B n s :=
  (dysonRemainder_succ A B n t).trans
    (exp_mul_intervalIntegral A B (continuous_dysonRemainder A B n) t)

/-- Comparison with the scalar exponential series, with the operator norm. -/
theorem norm_exp_le (A : Matrix m m ℂ) : ‖exp A‖ ≤ Real.exp ‖A‖ := by
  cases isEmpty_or_nonempty m with
  | inl h =>
    rw [Subsingleton.elim (exp A) 0, norm_zero]
    exact (Real.exp_pos _).le
  | inr h =>
    rw [exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, exp_eq_tsum_div]
    have hs := norm_expSeries_summable' (𝕂 := ℝ) A
    refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ?_)
      (Real.summable_pow_div_factorial ‖A‖))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le A n) (by positivity)

theorem norm_exp_smul_le (A : Matrix m m ℂ) {t c : ℝ} (ht : 0 ≤ t) (hc : ‖A‖ ≤ c) :
    ‖exp (t • A)‖ ≤ Real.exp (t * c) := by
  refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hc ht

/-- The same factorial estimate applies to the terms and the remainders.
Only the growth bound on the initial function changes. -/
theorem norm_volterra_le (A B : Matrix m m ℂ) (u : ℕ → ℝ → Matrix m m ℂ)
    (hu : ∀ n, Continuous (u n))
    (hrec : ∀ n t, u (n+1) t = ∫ s in (0 : ℝ)..t, exp ((t-s) • A) * B * u n s)
    {c : ℝ} (hc : ‖A‖ ≤ c) (h0 : ∀ t : ℝ, 0 ≤ t → ‖u 0 t‖ ≤ Real.exp (t * c))
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖u n t‖ ≤ Real.exp (t * c) * ((‖B‖ * t) ^ n / n !) := by
  induction n generalizing t with
  | zero => simpa using h0 t ht
  | succ n ih =>
    have hint : ∀ s ∈ Set.Icc (0 : ℝ) t,
        ‖exp ((t-s) • A) * B * u n s‖ ≤
          Real.exp (t * c) * (‖B‖ * ((‖B‖ * s) ^ n / n !)) := by
      intro s hs
      calc
        _ ≤ ‖exp ((t-s) • A) * B‖ * ‖u n s‖ := norm_mul_le _ _
        _ ≤ Real.exp ((t-s) * c) * ‖B‖ *
            (Real.exp (s * c) * ((‖B‖ * s) ^ n / n !)) := by
          refine mul_le_mul ?_ (ih hs.1) (norm_nonneg _) (by positivity)
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_exp_smul_le A (sub_nonneg.mpr hs.2) hc) (norm_nonneg _))
        _ = Real.exp (t * c) * (‖B‖ * ((‖B‖ * s) ^ n / n !)) := by
          rw [show t * c = (t-s) * c + s * c by ring, Real.exp_add]
          ring
    have he : Continuous fun s : ℝ => exp ((t-s) • A) :=
      (continuous_exp_smul A).comp (continuous_const.sub continuous_id)
    have hcont : Continuous fun s : ℝ => exp ((t-s) • A) * B * u n s :=
      (he.mul continuous_const).mul (hu n)
    rw [hrec]
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    refine (intervalIntegral.integral_mono_on ht (hcont.norm.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hint).trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simp_rw [mul_pow, mul_div_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem norm_dysonTerm_le (A B : Matrix m m ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dysonTerm A B n t‖ ≤ Real.exp (t * ‖A‖) * ((‖B‖ * t) ^ n / n !) :=
  norm_volterra_le A B _ (continuous_dysonTerm A B) (dysonTerm_succ_integral A B)
    le_rfl (fun _ h => norm_exp_smul_le A h le_rfl) n ht

theorem norm_dysonRemainder_le (A B : Matrix m m ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dysonRemainder A B n t‖ ≤ Real.exp (t * max ‖A‖ ‖A+B‖) * ((‖B‖ * t) ^ n / n !) := by
  refine norm_volterra_le A B _ (continuous_dysonRemainder A B)
    (dysonRemainder_succ_integral A B) (le_max_left _ _) (fun s hs => ?_) n ht
  rw [dysonRemainder_zero]
  exact norm_exp_smul_le (A+B) hs (le_max_right _ _)

/-! ### Convergence and the Gibbs exponential -/

theorem summable_norm_dysonTerm_of_nonneg (A B : Matrix m m ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun n => ‖dysonTerm A B n t‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_dysonTerm_le A B n ht)
    ((Real.summable_pow_div_factorial (‖B‖ * t)).mul_left (Real.exp (t * ‖A‖)))

theorem hasSum_dysonTerm_of_nonneg (A B : Matrix m m ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => dysonTerm A B n t) (exp (t • (A + B))) := by
  have hsum := (summable_norm_dysonTerm_of_nonneg A B ht).of_norm.hasSum
  have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, dysonTerm A B k t) atTop
      (𝓝 (exp (t • (A + B)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero := (FloorSemiring.tendsto_pow_div_factorial_atTop (‖B‖ * t)).const_mul
      (Real.exp (t * max ‖A‖ ‖A+B‖))
    rw [mul_zero] at hzero
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hzero
    rw [norm_sub_rev]
    exact norm_dysonRemainder_le A B n ht
  rwa [tendsto_nhds_unique hsum.tendsto_sum_nat hlim] at hsum

/-- A change of variables puts any real time on the unit interval. -/
theorem dysonTerm_smul (A B : Matrix m m ℂ) (c : ℝ) (n : ℕ) (t : ℝ) :
    dysonTerm (c • A) (c • B) n t = dysonTerm A B n (t*c) := by
  induction n generalizing t with
  | zero => rw [dysonTerm_zero, dysonTerm_zero, smul_smul]
  | succ n ih =>
    rw [dysonTerm_succ, dysonTerm_succ, smul_smul]
    refine congrArg (fun X : Matrix m m ℂ => exp ((t*c) • A) * X) ?_
    have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := t)
      (fun s : ℝ => exp ((-s) • A) * B * dysonTerm A B n s) c
    rw [zero_mul, ← intervalIntegral.integral_smul] at h
    refine Eq.trans ?_ h
    refine congrArg (fun f : ℝ → Matrix m m ℂ => ∫ s in (0 : ℝ)..t, f s) ?_
    funext s
    rw [ih, smul_smul, neg_mul, mul_smul_comm, smul_mul_assoc]

theorem summable_norm_dysonTerm (A B : Matrix m m ℂ) (t : ℝ) :
    Summable fun n => ‖dysonTerm A B n t‖ := by
  simpa only [dysonTerm_smul, one_mul] using
    summable_norm_dysonTerm_of_nonneg (t • A) (t • B) zero_le_one

theorem hasSum_dysonTerm (A B : Matrix m m ℂ) (t : ℝ) :
    HasSum (fun n => dysonTerm A B n t) (exp (t • (A + B))) := by
  simpa only [dysonTerm_smul, one_mul, one_smul, smul_add] using
    hasSum_dysonTerm_of_nonneg (t • A) (t • B) zero_le_one

theorem summable_dysonTerm (A B : Matrix m m ℂ) (t : ℝ) :
    Summable fun n => dysonTerm A B n t :=
  (hasSum_dysonTerm A B t).summable

/-- Each term has degree n in the interaction. -/
theorem dysonTerm_smul_right (A B : Matrix m m ℂ) (w : ℂ) (n : ℕ) (t : ℝ) :
    dysonTerm A (w • B) n t = w ^ n • dysonTerm A B n t := by
  induction n generalizing t with
  | zero => simp [dysonTerm_zero]
  | succ n ih =>
    rw [dysonTerm_succ, dysonTerm_succ, ← mul_smul_comm, ← intervalIntegral.integral_smul]
    congr 1
    congr 1
    funext s
    rw [ih, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, pow_succ]

theorem hasSum_interaction (A B : Matrix m m ℂ) (w : ℂ) (t : ℝ) :
    HasSum (fun n => w ^ n • dysonTerm A B n t) (exp (t • (A + w • B))) := by
  simpa only [dysonTerm_smul_right] using hasSum_dysonTerm A (w • B) t

/-- Complex inverse temperature is allowed since the time integral runs over [0,1]. -/
theorem hasSum_gibbs (H₀ V : Matrix m m ℂ) (β : ℂ) :
    HasSum (fun n => (-β) ^ n • dysonTerm ((-β) • H₀) V n 1) (exp ((-β) • (H₀ + V))) := by
  simpa only [smul_add, one_smul] using hasSum_interaction ((-β) • H₀) V (-β) 1

/-! ### Trace and matrix entries for a diagonal free generator -/

theorem hasSum_trace (A B : Matrix m m ℂ) (t : ℝ) :
    HasSum (fun n => Matrix.trace (dysonTerm A B n t)) (Matrix.trace (exp (t • (A+B)))) :=
  (hasSum_dysonTerm A B t).matrix_trace

theorem hasSum_trace_gibbs (H₀ V : Matrix m m ℂ) (β : ℂ) :
    HasSum (fun n => (-β) ^ n * Matrix.trace (dysonTerm ((-β) • H₀) V n 1))
      (Matrix.trace (exp ((-β) • (H₀ + V)))) := by
  simpa only [Matrix.trace_smul, smul_eq_mul] using (hasSum_gibbs H₀ V β).matrix_trace

theorem hasSum_weighted_trace (W A B : Matrix m m ℂ) (w : ℂ) (t : ℝ) :
    HasSum (fun n => w ^ n * Matrix.trace (W * dysonTerm A B n t))
      (Matrix.trace (W * exp (t • (A + w • B)))) := by
  simpa only [mul_smul_comm, Matrix.trace_smul, smul_eq_mul] using
    ((hasSum_interaction A B w t).mul_left W).matrix_trace

theorem exp_smul_diagonal (d : m → ℂ) (t : ℝ) :
    exp (t • Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (t * d i)) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, Complex.real_smul, Complex.exp_eq_exp_ℂ]

theorem dysonTerm_diagonal_zero (d : m → ℂ) (B : Matrix m m ℂ) (t : ℝ) (i j : m) :
    dysonTerm (Matrix.diagonal d) B 0 t i j = if i = j then Complex.exp (t * d i) else 0 := by
  rw [dysonTerm_zero, exp_smul_diagonal]
  by_cases h : i = j <;> simp [h]

/-- The final time interval contributes the free exponential at state i.
The sum chooses the state k just before the last insertion of B. -/
theorem dysonTerm_diagonal_succ (d : m → ℂ) (B : Matrix m m ℂ) (n : ℕ) (t : ℝ) (i j : m) :
    dysonTerm (Matrix.diagonal d) B (n+1) t i j =
      ∫ s in (0 : ℝ)..t, Complex.exp (↑(t-s) * d i) *
        ∑ k, B i k * dysonTerm (Matrix.diagonal d) B n s k j := by
  let A := Matrix.diagonal d
  let F (s : ℝ) := exp ((t-s) • A) * B * dysonTerm A B n s
  have he : Continuous fun s : ℝ => exp ((t-s) • A) :=
    (continuous_exp_smul A).comp (continuous_const.sub continuous_id)
  have hF : Continuous F := (he.mul continuous_const).mul (continuous_dysonTerm A B n)
  let L : Matrix m m ℂ →L[ℂ] ℂ :=
    ⟨Matrix.entryLinearMap ℂ ℂ i j, continuous_id.matrix_elem i j⟩
  have hi : (∫ s in (0 : ℝ)..t, F s) i j = ∫ s in (0 : ℝ)..t, F s i j :=
    (L.intervalIntegral_comp_comm (hF.intervalIntegrable 0 t)).symm
  rw [dysonTerm_succ_integral]
  refine hi.trans ?_
  congr 1
  funext s
  unfold F A
  rw [exp_smul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply]

end XXZ.AnnalsGibbs.Original.Dyson
