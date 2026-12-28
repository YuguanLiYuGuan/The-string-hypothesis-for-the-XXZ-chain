import AnnalsGibbs.ClaudeTBASpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
The equations of Section 4.4 for a table with J rows, complete or truncated.  Subtracting the
constant solution, Y = h - h⁰ and w = l - l⁰ satisfy w = 𝒦 Y + f and Y_j = φ_j(w_j) with
φ_j(t) = log(1 + β(eᵗ - 1) + γ(e²ᵗ - 1)), where γ = 0 except in the terminal row.  The kernels
are finite positive measures.  Two solutions differ by a solution of the linear equation with
the filling averaged along the segment between them, so the elimination gives uniqueness and a
Lipschitz bound in every space on which the convolutions act.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- A Banach lattice of bounded continuous functions with the actions of the convolutions and
of the multiplications. -/
structure Rep (E : Type*) [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [NormedSpace ℝ E] where
  fn : E →L[ℝ] (ℝ →ᵇ ℝ)
  inj : Function.Injective fn
  nonneg : ∀ f : E, 0 ≤ f ↔ ∀ x, 0 ≤ fn f x
  cv : (ν : Measure ℝ) → [IsFiniteMeasure ν] → E →L[ℝ] E
  fn_cv : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (f : E), fn (cv ν f) = cvB ν (fn f)
  cv_norm : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ‖cv ν‖ ≤ ν.real univ
  mu : (ℝ →ᵇ ℝ) → E →L[ℝ] E
  fn_mu : ∀ (a : ℝ →ᵇ ℝ) (f : E), fn (mu a f) = a * fn f

/-- The bounded continuous functions. -/
def repB : Rep (ℝ →ᵇ ℝ) where
  fn := ContinuousLinearMap.id ℝ _
  inj := Function.injective_id
  nonneg _ := Iff.rfl
  cv ν := cvB ν
  fn_cv _ _ _ := rfl
  cv_norm ν := cvB_norm ν
  mu a := ContinuousLinearMap.mul ℝ (ℝ →ᵇ ℝ) a
  fn_mu _ _ := rfl

/-- The bounded continuous integrable functions. -/
def repE : Rep BInt where
  fn := BInt.incl
  inj := BInt.incl_injective
  nonneg _ := BInt.nonneg_iff
  cv ν := cvE ν
  fn_cv _ _ _ := rfl
  cv_norm ν := cvE_norm ν
  mu a := mulE a
  fn_mu _ _ := rfl

namespace Rep
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] (ρ : Rep E)

theorem ext {f g : E} (h : ∀ x, ρ.fn f x = ρ.fn g x) : f = g :=
  ρ.inj (BoundedContinuousFunction.ext h)

theorem mu_apply (a : ℝ →ᵇ ℝ) (f : E) (x : ℝ) : ρ.fn (ρ.mu a f) x = a x * ρ.fn f x := by
  rw [ρ.fn_mu]; rfl

theorem cv_pos (ν : Measure ℝ) [IsFiniteMeasure ν] : Pos (ρ.cv ν) := fun f hf => by
  rw [ρ.nonneg] at hf ⊢
  rw [ρ.fn_cv]
  exact cvB_pos ν _ hf

theorem cv_add (ν ν' : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] :
    ρ.cv (ν + ν') = ρ.cv ν + ρ.cv ν' := by
  refine ContinuousLinearMap.ext fun f => ρ.inj ?_
  rw [ρ.fn_cv, cvB_add]
  change cvB ν (ρ.fn f) + cvB ν' (ρ.fn f) = ρ.fn (ρ.cv ν f + ρ.cv ν' f)
  rw [map_add, ρ.fn_cv, ρ.fn_cv]

theorem cv_conv (ν ν' : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] :
    ρ.cv (ν ∗ ν') = ρ.cv ν * ρ.cv ν' := by
  refine ContinuousLinearMap.ext fun f => ρ.inj ?_
  rw [ρ.fn_cv, cvB_conv]
  change cvB ν (cvB ν' (ρ.fn f)) = ρ.fn (ρ.cv ν (ρ.cv ν' f))
  rw [ρ.fn_cv, ρ.fn_cv]

theorem cv_congr {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (h : ν = ν') :
    ρ.cv ν = ρ.cv ν' := by subst h; rfl

theorem cv_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ν = 0) : ρ.cv ν = 0 := by
  subst h
  have := ρ.cv_norm 0
  simpa using this

theorem mu_pos {a : ℝ →ᵇ ℝ} (ha : ∀ x, 0 ≤ a x) : Pos (ρ.mu a) := fun f hf => by
  rw [ρ.nonneg] at hf ⊢
  intro x
  rw [ρ.mu_apply]
  exact mul_nonneg (ha x) (hf x)

theorem mu_le {a : ℝ →ᵇ ℝ} {c : ℝ} (ha : ∀ x, a x ≤ c) :
    Pos (c • (1 : E →L[ℝ] E) - ρ.mu a) := fun f hf => by
  rw [ρ.nonneg] at hf ⊢
  intro x
  change 0 ≤ ρ.fn (c • f - ρ.mu a f) x
  rw [map_sub, map_smul, sub_apply, ρ.mu_apply]
  change 0 ≤ c * ρ.fn f x - _
  rw [← sub_mul]
  exact mul_nonneg (sub_nonneg.2 (ha x)) (hf x)

theorem mu_norm {a : ℝ →ᵇ ℝ} {c : ℝ} (h0 : ∀ x, 0 ≤ a x) (ha : ∀ x, a x ≤ c) :
    ‖ρ.mu a‖ ≤ c := by
  have hc : 0 ≤ c := (h0 0).trans (ha 0)
  refine ((ρ.mu_pos h0).opNorm_le (ρ.mu_le ha)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_of_le_one_right hc ContinuousLinearMap.norm_id_le

end Rep

/-! ### The function φ and its derivative -/

section Phi
variable {β γ : ℝ}

/-- 1 + β(eᵗ - 1) + γ(e²ᵗ - 1). -/
def den (β γ t : ℝ) : ℝ := 1 - β - γ + β * Real.exp t + γ * Real.exp (2*t)

/-- φ = log den, the deviation of h as a function of the deviation of l. -/
def phi (β γ t : ℝ) : ℝ := Real.log (den β γ t)

/-- The filling φ′. -/
def fl (β γ t : ℝ) : ℝ := (β * Real.exp t + 2 * γ * Real.exp (2*t)) / den β γ t

/-- Admissible weights. -/
def Wt (β γ : ℝ) : Prop := 0 ≤ β ∧ 0 ≤ γ ∧ β + γ < 1

theorem den_pos (h : Wt β γ) (t : ℝ) : 0 < den β γ t := by
  have h1 := mul_nonneg h.1 (Real.exp_pos t).le
  have h2 := mul_nonneg h.2.1 (Real.exp_pos (2*t)).le
  have h3 := h.2.2
  unfold den; linarith

theorem exp_phi (h : Wt β γ) (t : ℝ) : Real.exp (phi β γ t) = den β γ t :=
  Real.exp_log (den_pos h t)

theorem hasDerivAt_den (β γ t : ℝ) :
    HasDerivAt (den β γ) (β * Real.exp t + 2 * γ * Real.exp (2*t)) t := by
  have h1 := (Real.hasDerivAt_exp t).const_mul β
  have h2 := (((hasDerivAt_id t).const_mul 2).exp).const_mul γ
  have h3 := (h1.const_add (1 - β - γ)).add h2
  refine h3.congr_deriv ?_
  simp only [id]; ring

theorem hasDerivAt_phi (h : Wt β γ) (t : ℝ) : HasDerivAt (phi β γ) (fl β γ t) t :=
  (hasDerivAt_den β γ t).log (den_pos h t).ne'

theorem fl_nonneg (h : Wt β γ) (t : ℝ) : 0 ≤ fl β γ t := by
  have := h.1; have := h.2.1
  exact div_nonneg (by positivity) (den_pos h t).le

theorem fl_le_two (h : Wt β γ) (t : ℝ) : fl β γ t ≤ 2 := by
  rw [fl, div_le_iff₀ (den_pos h t), den]
  have h1 := mul_nonneg h.1 (Real.exp_pos t).le
  have h3 := h.2.2
  linarith

theorem fl_le_one (h : Wt β γ) (h0 : γ = 0) (t : ℝ) : fl β γ t ≤ 1 := by
  rw [fl, div_le_iff₀ (den_pos h t), den]
  have h3 := h.2.2
  subst h0
  linarith

theorem continuous_den (β γ : ℝ) : Continuous (den β γ) := by unfold den; fun_prop

theorem continuous_fl (h : Wt β γ) : Continuous (fl β γ) := by
  have h1 : Continuous fun t : ℝ => β * Real.exp t + 2 * γ * Real.exp (2*t) := by fun_prop
  exact h1.div (continuous_den β γ) fun t => (den_pos h t).ne'

theorem continuous_phi (h : Wt β γ) : Continuous (phi β γ) :=
  (continuous_den β γ).log fun t => (den_pos h t).ne'

theorem phi_zero (β γ : ℝ) : phi β γ 0 = 0 := by
  have h : den β γ 0 = 1 := by unfold den; rw [mul_zero, Real.exp_zero]; ring
  rw [phi, h, Real.log_one]

theorem continuous_path (h : Wt β γ) (w w' : ℝ →ᵇ ℝ) :
    Continuous (Function.uncurry fun x t : ℝ => fl β γ (w' x + t * (w x - w' x))) := by
  have h1 : Continuous fun p : ℝ × ℝ => w' p.1 + p.2 * (w p.1 - w' p.1) :=
    ((map_continuous w').comp continuous_fst).add
      (continuous_snd.mul (((map_continuous w).comp continuous_fst).sub
        ((map_continuous w').comp continuous_fst)))
  exact (continuous_fl h).comp h1

/-- The filling averaged over the segment from w' to w. -/
def mfl (h : Wt β γ) (w w' : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => ∫ t in (0:ℝ)..1, fl β γ (w' x + t * (w x - w' x)))
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_path h w w') 0 1) 2 fun x => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) fun t _ => ?_).trans
      (by norm_num)
    rw [Real.norm_of_nonneg (fl_nonneg h _)]
    exact fl_le_two h _

theorem mfl_apply (h : Wt β γ) (w w' : ℝ →ᵇ ℝ) (x : ℝ) :
    mfl h w w' x = ∫ t in (0:ℝ)..1, fl β γ (w' x + t * (w x - w' x)) := rfl

theorem fl_path_integrable (h : Wt β γ) (a c : ℝ) :
    IntervalIntegrable (fun t => fl β γ (a + t * c)) volume 0 1 :=
  ((continuous_fl h).comp (by fun_prop)).intervalIntegrable 0 1

theorem mfl_nonneg (h : Wt β γ) (w w' : ℝ →ᵇ ℝ) (x : ℝ) : 0 ≤ mfl h w w' x :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => fl_nonneg h _

theorem mfl_le (h : Wt β γ) {c : ℝ} (hc : ∀ t, fl β γ t ≤ c) (w w' : ℝ →ᵇ ℝ) (x : ℝ) :
    mfl h w w' x ≤ c := by
  have := intervalIntegral.integral_mono_on zero_le_one
    (fl_path_integrable h (w' x) (w x - w' x)) (intervalIntegrable_const (c := c))
    fun t _ => hc _
  rw [mfl_apply]
  simpa using this

theorem phi_sub (h : Wt β γ) (w w' : ℝ →ᵇ ℝ) (x : ℝ) :
    phi β γ (w x) - phi β γ (w' x) = mfl h w w' x * (w x - w' x) := by
  have h1 : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => phi β γ (w' x + t * (w x - w' x)))
      (fl β γ (w' x + t * (w x - w' x)) * (w x - w' x)) t := fun t _ => by
    have h2 : HasDerivAt (fun t : ℝ => w' x + t * (w x - w' x)) (w x - w' x) t := by
      simpa using ((hasDerivAt_id t).mul_const (w x - w' x)).const_add (w' x)
    exact (hasDerivAt_phi h _).comp t h2
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((fl_path_integrable h (w' x) (w x - w' x)).mul_const _)
  rw [intervalIntegral.integral_mul_const] at h3
  rw [mfl_apply, h3]
  simp

end Phi

/-! ### The equations of a table -/

/-- The data of a table with rows 1, …, J.  In a complete table the last row is terminal
(two), P = 0 and V_J = 2 s_J.  In a truncated table the last row is ordinary and carries the
diagonal kernel P, with V_J = s_J + (P + P') * V_J. -/
structure Sys (J : ℕ) where
  s : ℕ → Measure ℝ
  V : ℕ → Measure ℝ
  P : Measure ℝ
  P' : Measure ℝ
  sw : ℕ → Prop
  sg : ℕ → ℝ
  two : Prop
  b₁ : ℕ → ℝ → ℝ
  b₂ : ℕ → ℝ → ℝ
  one_le : 1 ≤ J
  fs : ∀ j, IsFiniteMeasure (s j)
  fV : ∀ j, IsFiniteMeasure (V j)
  fP : IsFiniteMeasure P
  fP' : IsFiniteMeasure P'
  s_mass : ∀ j, (s j).real univ ≤ 1 / 2
  V_mass : ∀ j, (V j).real univ ≤ 1
  step : ∀ j, 1 ≤ j → j < J → V j = s j + (s (j+1) ∗ V (j+1)) ∗ V j
  last_two : two → P = 0 ∧ V J = s J + s J
  last_one : ¬ two → (P + P').real univ ≤ 1 / 2 ∧ V J = s J + (P + P') ∗ V J
  sg_sq : ∀ j, sg j * sg j = 1
  sg_succ : ∀ j, 1 ≤ j → j < J → sg (j+1) = if sw j then - sg j else sg j
  wt : ∀ j z, Wt (b₁ j z) (b₂ j z)
  b₂_zero : ∀ j, (j < J ∨ ¬ two) → ∀ z, b₂ j z = 0
  b₁_an : ∀ j, ContDiff ℝ ω (b₁ j)
  b₂_an : ∀ j, ContDiff ℝ ω (b₂ j)

attribute [instance] Sys.fs Sys.fV Sys.fP Sys.fP'

namespace Sys
variable {J : ℕ} (S : Sys J)

/-- Admissible fillings: at most one in ordinary rows and at most two in the terminal row. -/
structure Fill (q : ℕ → ℝ →ᵇ ℝ) : Prop where
  nonneg : ∀ j x, 0 ≤ q j x
  le_one : ∀ j, (j < J ∨ ¬ S.two) → ∀ x, q j x ≤ 1
  le_two : ∀ j x, q j x ≤ 2

section Linear
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] [CompleteSpace E] (ρ : Rep E)

theorem P_norm (h : ¬ S.two) : ‖ρ.cv S.P‖ ≤ 1 / 2 := by
  refine (ρ.cv_norm _).trans (le_trans ?_ (S.last_one h).1)
  rw [measureReal_add_apply]
  exact le_add_of_nonneg_right measureReal_nonneg

theorem qP_norm {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) : ‖ρ.mu (q J) * ρ.cv S.P‖ ≤ 1 / 2 := by
  by_cases h : S.two
  · rw [ρ.cv_eq_zero (S.last_two h).1, mul_zero, norm_zero]; norm_num
  · refine (norm_mul_le _ _).trans ?_
    calc _ ≤ 1 * (1 / 2) := mul_le_mul (ρ.mu_norm (hq.nonneg J) (hq.le_one J (Or.inr h)))
          (S.P_norm ρ h) (norm_nonneg _) zero_le_one
      _ = 1 / 2 := by norm_num

/-- The operators of the elimination. -/
def rows {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) : Rows E J where
  s j := ρ.cv (S.s j)
  V j := ρ.cv (S.V j)
  q j := ρ.mu (q j)
  P₀ := ρ.cv S.P
  sw := S.sw
  s_pos j := ρ.cv_pos _
  V_pos j := ρ.cv_pos _
  s_norm j := (ρ.cv_norm _).trans (S.s_mass j)
  V_norm j := (ρ.cv_norm _).trans (S.V_mass j)
  q_pos j := ρ.mu_pos (hq.nonneg j)
  q_le j _ h2 := by
    have := ρ.mu_le (hq.le_one j (Or.inl h2))
    rwa [one_smul] at this
  step j h1 h2 := by
    nth_rewrite 1 [ρ.cv_congr (S.step j h1 h2)]
    rw [ρ.cv_add, ρ.cv_conv, ρ.cv_conv]
  P₀_pos := ρ.cv_pos _
  P₀_norm := S.qP_norm ρ hq
  last := by
    by_cases h : S.two
    · have hP := ρ.cv_eq_zero (S.last_two h).1
      have h1 : geo (ρ.mu (q J) * ρ.cv S.P) = 1 := by
        have := geo_mul (A := (0 : E →L[ℝ] E)) (by simp)
        rw [hP, mul_zero]
        simpa using this
      have h2 : ρ.cv (S.V J) - geo (ρ.mu (q J) * ρ.cv S.P) * ρ.mu (q J) * ρ.cv (S.s J) =
          ((2:ℝ) • (1 : E →L[ℝ] E) - ρ.mu (q J)) * ρ.cv (S.s J) := by
        rw [h1, one_mul, ρ.cv_congr (S.last_two h).2, ρ.cv_add, sub_mul, smul_mul_assoc, one_mul,
          two_smul]
      rw [h2]
      exact (ρ.mu_le (hq.le_two J)).mul (ρ.cv_pos _)
    · have h1 := ρ.mu_le (hq.le_one J (Or.inr h))
      rw [one_smul] at h1
      have h2 : ρ.cv (S.V J) = ρ.cv (S.s J) + ρ.cv (S.P + S.P') * ρ.cv (S.V J) := by
        nth_rewrite 1 [ρ.cv_congr (S.last_one h).2]
        rw [ρ.cv_add, ρ.cv_conv]
      have h3 : Pos (ρ.cv (S.P + S.P') - ρ.cv S.P) := by
        rw [ρ.cv_add, add_sub_cancel_left]; exact ρ.cv_pos _
      exact (row_response (ρ.mu_pos (hq.nonneg J)) h1 (ρ.cv_pos _) h3 (ρ.cv_pos _) (ρ.cv_pos _)
        (ρ.cv_pos _) ((S.qP_norm ρ hq).trans_lt (by norm_num)) h2).2

/-- The operator 𝒦 of (planeK), with ε_j = σ_j σ_{j-1} and D_j = s_{j+1} * V_{j+1}. -/
def K (Y : ℕ → E) (j : ℕ) : E :=
  (S.sg j * S.sg (j-1)) • ρ.cv (S.s j) (Y (j-1)) + if j = J then ρ.cv S.P (Y j) else
    ρ.cv (S.s (j+1)) (Y (j+1)) + if S.sw j then ρ.cv (S.s (j+1) ∗ S.V (j+1)) (Y j) else 0

theorem K_congr {Y Y' : ℕ → E} {j : ℕ} (h0 : Y (j-1) = Y' (j-1)) (h1 : Y j = Y' j)
    (h2 : j ≠ J → Y (j+1) = Y' (j+1)) : S.K ρ Y j = S.K ρ Y' j := by
  unfold K
  rw [h0, h1]
  split_ifs with a b
  · rfl
  · rw [h2 a]
  · rw [h2 a]

theorem K_sub (Y Y' : ℕ → E) (j : ℕ) :
    S.K ρ (fun i => Y i - Y' i) j = S.K ρ Y j - S.K ρ Y' j := by
  unfold K
  split_ifs <;> simp only [map_sub, smul_sub] <;> abel

/-- 𝒦ᵀ = Σ 𝒦 Σ is the coupling of the elimination. -/
theorem cpl_sg {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) (Y : ℕ → E) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    (S.rows ρ hq).cpl (fun i => S.sg i • Y i) j = S.sg j • S.K ρ Y j := by
  have e0 : S.sg (j-1) • ρ.cv (S.s j) (Y (j-1)) =
      S.sg j • ((S.sg j * S.sg (j-1)) • ρ.cv (S.s j) (Y (j-1))) := by
    rw [smul_smul, ← mul_assoc, S.sg_sq, one_mul]
  change ρ.cv (S.s j) (S.sg (j-1) • Y (j-1)) + (if j = J then ρ.cv S.P (S.sg j • Y j) else
    if S.sw j then (ρ.cv (S.s (j+1)) * ρ.cv (S.V (j+1))) (S.sg j • Y j) -
      ρ.cv (S.s (j+1)) (S.sg (j+1) • Y (j+1)) else ρ.cv (S.s (j+1)) (S.sg (j+1) • Y (j+1))) = _
  rw [K, smul_add, ← e0, map_smul]
  congr 1
  split_ifs with a b
  · rw [map_smul]
  · have h3 := S.sg_succ j h1 (lt_of_le_of_ne h2 a)
    rw [ite_eq_left b] at h3
    rw [h3, map_smul, map_smul, ← ρ.cv_conv, neg_smul, sub_neg_eq_add, smul_add, add_comm]
  · have h3 := S.sg_succ j h1 (lt_of_le_of_ne h2 a)
    rw [ite_eq_right b] at h3
    rw [h3, map_smul, add_zero]

theorem sg_smul_smul (j : ℕ) (f : E) : S.sg j • S.sg j • f = f := by
  rw [smul_smul, S.sg_sq, one_smul]

theorem sg_abs (j : ℕ) : |S.sg j| = 1 := by
  have h := S.sg_sq j
  have h1 : |S.sg j| * |S.sg j| = 1 := by rw [abs_mul_abs_self, h]
  nlinarith [abs_nonneg (S.sg j)]

/-- The linear equation Y = g + q 𝒦 Y in the form used by the elimination. -/
theorem lin_iff {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) (g Y : ℕ → E) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    Y j = g j + ρ.mu (q j) (S.K ρ Y j) ↔
      S.sg j • Y j = S.sg j • g j +
        (S.rows ρ hq).q j ((S.rows ρ hq).cpl (fun i => S.sg i • Y i) j) := by
  rw [S.cpl_sg ρ hq Y h1 h2]
  have e : (S.rows ρ hq).q j (S.sg j • S.K ρ Y j) = S.sg j • ρ.mu (q j) (S.K ρ Y j) :=
    map_smul (ρ.mu (q j)) _ _
  rw [e, ← smul_add]
  constructor
  · intro h; exact congrArg _ h
  · intro h
    have := congrArg (S.sg j • ·) h
    simpa only [S.sg_smul_smul] using this

/-- Existence for the linear equation. -/
theorem lin_exists {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) (g : ℕ → E) :
    ∃ Y : ℕ → E, Y 0 = 0 ∧ ∀ i, 1 ≤ i → i ≤ J → Y i = g i + ρ.mu (q i) (S.K ρ Y i) := by
  obtain ⟨H, h0, h⟩ := (S.rows ρ hq).exists_solution S.one_le fun i => S.sg i • g i
  refine ⟨fun i => S.sg i • H i, by simp [h0], fun i h1 h2 => ?_⟩
  refine (S.lin_iff ρ hq g (fun i => S.sg i • H i) h1 h2).2 ?_
  simp only [S.sg_smul_smul]
  exact h i h1 h2

/-- The bound for the linear equation. -/
theorem lin_norm {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) {g Y : ℕ → E} {B : ℝ} (h0 : Y 0 = 0)
    (h : ∀ i, 1 ≤ i → i ≤ J → Y i = g i + ρ.mu (q i) (S.K ρ Y i))
    (hg : ∀ i, 1 ≤ i → i ≤ J → ‖g i‖ ≤ B) (hB : 0 ≤ B) (i : ℕ) (hi : i ≤ J) :
    ‖Y i‖ ≤ i * (2 * J * B) := by
  have h1 := (S.rows ρ hq).solution_norm (H := fun i => S.sg i • Y i) (g := fun i => S.sg i • g i)
    (B := B) (by simp [h0]) (fun i a b => (S.lin_iff ρ hq g Y a b).1 (h i a b))
    (fun i a b => by rw [norm_smul, Real.norm_eq_abs, S.sg_abs, one_mul]; exact hg i a b) hB i hi
  rwa [norm_smul, Real.norm_eq_abs, S.sg_abs, one_mul] at h1

theorem lin_unique {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) {g Y Y' : ℕ → E} (h0 : Y 0 = 0)
    (h0' : Y' 0 = 0) (h : ∀ i, 1 ≤ i → i ≤ J → Y i = g i + ρ.mu (q i) (S.K ρ Y i))
    (h' : ∀ i, 1 ≤ i → i ≤ J → Y' i = g i + ρ.mu (q i) (S.K ρ Y' i)) {i : ℕ} (hi : i ≤ J) :
    Y i = Y' i := by
  have h1 := S.lin_norm ρ hq (Y := fun i => Y i - Y' i) (g := fun _ => 0) (B := 0)
    (by simp [h0, h0']) (fun i a b => by
      rw [K_sub, map_sub, zero_add]
      nth_rewrite 1 [h i a b, h' i a b]
      abel) (fun i _ _ => by simp) le_rfl i hi
  simp only [mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-! ### Solutions of the nonlinear equation -/

/-- Y solves the equation with input f at field z: Y_j = φ_j((𝒦 Y)_j + f_j). -/
def IsSol (z : ℝ) (f Y : ℕ → E) : Prop :=
  Y 0 = 0 ∧ ∀ j, 1 ≤ j → j ≤ J → ∀ x,
    ρ.fn (Y j) x = phi (S.b₁ j z) (S.b₂ j z) (ρ.fn (S.K ρ Y j + f j) x)

/-- The averaged fillings between two solutions are admissible. -/
theorem mfl_fill (z : ℝ) (w w' : ℕ → ℝ →ᵇ ℝ) :
    S.Fill fun j => mfl (S.wt j z) (w j) (w' j) where
  nonneg j x := mfl_nonneg _ _ _ x
  le_one j h x := mfl_le _ (fl_le_one (S.wt j z) (S.b₂_zero j h z)) _ _ x
  le_two j x := mfl_le _ (fl_le_two (S.wt j z)) _ _ x

/-- Lipschitz dependence on the input, with a constant depending only on J. -/
theorem sol_lipschitz {z : ℝ} {f f' Y Y' : ℕ → E} (h : S.IsSol ρ z f Y) (h' : S.IsSol ρ z f' Y')
    {B : ℝ} (hB : ∀ j, 1 ≤ j → j ≤ J → ‖f j - f' j‖ ≤ B) (i : ℕ) (hi : i ≤ J) :
    ‖Y i - Y' i‖ ≤ i * (2 * J * (2 * B)) := by
  have hq := S.mfl_fill z (fun j => ρ.fn (S.K ρ Y j + f j)) fun j => ρ.fn (S.K ρ Y' j + f' j)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl S.one_le)
  refine S.lin_norm ρ hq (Y := fun i => Y i - Y' i)
    (g := fun j => ρ.mu (mfl (S.wt j z) (ρ.fn (S.K ρ Y j + f j)) (ρ.fn (S.K ρ Y' j + f' j)))
      (f j - f' j)) (by simp [h.1, h'.1]) (fun j h1 h2 => ?_) (fun j h1 h2 => ?_)
      (by positivity) i hi
  · rw [K_sub, ← map_add]
    refine ρ.ext fun x => ?_
    rw [map_sub, sub_apply, h.2 j h1 h2 x, h'.2 j h1 h2 x, ρ.mu_apply,
      phi_sub (S.wt j z)]
    congr 1
    simp only [map_add, map_sub, add_apply,
      sub_apply]
    ring
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (ρ.mu_norm (hq.nonneg j) (hq.le_two j)) (hB j h1 h2) (norm_nonneg _)
      zero_le_two

theorem sol_unique {z : ℝ} {f Y Y' : ℕ → E} (h : S.IsSol ρ z f Y) (h' : S.IsSol ρ z f Y')
    {i : ℕ} (hi : i ≤ J) : Y i = Y' i := by
  have h1 := S.sol_lipschitz ρ h h' (B := 0) (fun j _ _ => by simp) i hi
  simp only [mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end Linear
end Sys

#print axioms Sys.lin_exists
#print axioms Sys.sol_lipschitz
end XXZ.AnnalsGibbs.TBA.Plane
end
