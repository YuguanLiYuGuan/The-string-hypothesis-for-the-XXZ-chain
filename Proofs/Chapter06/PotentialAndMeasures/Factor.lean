import AFYEnd
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Filter MeasureTheory Metric
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- An edge or a factor of the product estimate of Section 4. All four
functions on the right are taken in the same scalar normalization. -/
def InversionAt (N : ℕ) (C : ℝ) (a : ℂ) : Prop :=
  Real.exp (-(C * N)) ≤ ‖a‖ ∨
    ∃ b p q : ℂ, ‖b‖ ≤ Real.exp (C * N) ∧
      Real.exp (-(C * N)) ≤ ‖p‖ ∧ Real.exp (-(C * N)) ≤ ‖q‖ ∧
      ‖a * b / (p * q) - 1‖ ≤ 1/2

theorem InversionAt.lower {N : ℕ} {C : ℝ} {a : ℂ}
    (h : InversionAt N C a) (hN : 0 < N) (hC : 0 ≤ C) :
    Real.exp (-((3*C+1)*N)) ≤ ‖a‖ := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  rcases h with h|⟨b,p,q,hb,hp,hq,h⟩
  · exact (Real.exp_le_exp.mpr (by nlinarith)).trans h
  have h₁ : 1/2 ≤ ‖a * b / (p * q)‖ := by
    have ht := norm_sub_norm_le (1:ℂ) (a*b/(p*q))
    rw [norm_one, norm_sub_rev] at ht
    linarith
  rw [norm_div,norm_mul,norm_mul,
    le_div_iff₀ (mul_pos ((Real.exp_pos _).trans_le hp) ((Real.exp_pos _).trans_le hq))] at h₁
  have h₂ : 1 ≤ (1/2:ℝ) * Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (C * N))
  calc
    _ ≤ Real.exp (-((3*C+1)*N)) * Real.exp (C*N) * (1/2 * Real.exp N) :=
      le_mul_of_one_le_right (by positivity) h₂
    _ = 1/2 * (Real.exp (-(C*N)) * Real.exp (-(C*N))) := by
      rw [← Real.exp_add, ← Real.exp_add, mul_left_comm,
        ← Real.exp_add, show -( (3*C+1) * (N:ℝ)) + C*N + N = -(C*N) + -(C*N) by ring]
    _ ≤ 1/2 * (‖p‖ * ‖q‖) := by gcongr
    _ ≤ ‖a‖ * ‖b‖ := h₁
    _ ≤ ‖a‖ * Real.exp (C*N) := by gcongr

structure FusedFactor (N : ℕ) (C R : ℝ) (y : ℝ → ℝ) (u v : ℝ) (A : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ A (closedBall 0 R)
  upper : ∀ z ∈ closedBall (0:ℂ) R, ‖A z‖ ≤ Real.exp (C * N)
  inv : ∀ x ∈ Icc u v, InversionAt N C (A (y x))

variable {N d : ℕ} {C R u v : ℝ} {y : ℝ → ℝ} {A : Fin d → ℂ → ℂ}

theorem product_control (h : ∀ j, FusedFactor N C R y u v (A j)) (hN : 0 < N) (hC : 0 ≤ C) :
    AnalyticOnNhd ℂ (fun z => ∏ j, A j z) (closedBall 0 R) ∧
    (∀ z ∈ closedBall (0:ℂ) R, ‖∏ j, A j z‖ ≤ Real.exp (d * C * N)) ∧
    ∀ x ∈ Icc u v, Real.exp (-(d * (3*C+1) * N)) ≤ ‖∏ j, A j (y x)‖ := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact Finset.analyticAt_fun_prod _ fun j _ => (h j).hol z hz
  · intro z hz
    rw [norm_prod, mul_assoc, Real.exp_nat_mul]
    simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
      (fun j _ => norm_nonneg (A j z)) (fun j _ => (h j).upper z hz)
  · intro x hx
    rw [norm_prod, mul_assoc, ← mul_neg, Real.exp_nat_mul]
    simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
      (fun _ _ => (Real.exp_pos (-((3*C+1)*N))).le) (fun j _ => ((h j).inv x hx).lower hN hC)

/-- The same nonzero scalar clears the poles of both factors and edges. -/
theorem rescale_product {A B p q w : ℂ} (hw : w ≠ 0) :
    (w*A)*(w*B)/((w*p)*(w*q)) = A*B/(p*q) := by
  rw [mul_mul_mul_comm w A, mul_mul_mul_comm w p, mul_div_mul_left _ _ (mul_ne_zero hw hw)]

/-- The finite boundary factor can depend on the small real test interval.
The rate in the exponential only uses the uniform lower bound on the
normalized site weight. -/
theorem edge_lower {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ A z : ℂ, b ≤ ‖A‖ → Real.exp (-C) ≤ ‖z‖ →
      Real.exp (-((C+1)*n)) ≤ ‖A * z^n‖ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (-Real.log b))] with n hn
  intro A z ha hz
  have he : Real.exp (-(n:ℝ)) ≤ b := (Real.le_log_iff_exp_le hb).mp (by change -Real.log b ≤ (n:ℝ) at hn; linarith)
  rw [norm_mul, norm_pow, show -((C+1)*n) = -(n:ℝ) + n*(-C) by ring,
      Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (he.trans ha) (pow_le_pow_left₀ (Real.exp_pos _).le hz n)
    (by positivity) (norm_nonneg A)

#print axioms rescale_product
#print axioms edge_lower
#print axioms InversionAt.lower
#print axioms product_control
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
