import XXZ.Paper93BIBall

/-!
# Variation of the centre differential in Proposition 3.7

The input of the centre equation consists of the lower coefficients of
the monic polynomial P and of S. Along a line the known quadratic
expansion gives every component of the Fréchet derivative. Subtracting
two such derivatives cancels the leading term of P. The convolution
formula then gives a bound independent of the base points.
-/

noncomputable section
open Finset Polynomial
namespace XXZ.Paper93B.Centre
open Step61.Auxiliary Step61.Chart
open Step65.Orbits.Nodes (lower lower_coeff first_eq second_eq monic_shift lower_shift)
variable {k : ℕ}
set_option maxHeartbeats 480000

private theorem first_along (x v : Values k 0) (t : ℂ) :
    first (x + t • v) = first x + Polynomial.C t * lower (v ∘ Sum.inl) := by
  rw [first_eq, first_eq]
  exact monic_shift _ _ _

private theorem second_along (x v : Values k 0) (t : ℂ) :
    second ordinary (x + t • v) = second ordinary x + Polynomial.C t * lower (v ∘ Sum.inr) := by
  rw [second_eq, second_eq]
  exact lower_shift _ _ _

/-- Directional derivative in all coefficient directions at once. -/
theorem auxiliary_derivative_coeff (x v : Values k 0) (i : Var k 0) :
    fderiv ℂ (auxiliaryMap k) x v i =
      (change (first x) (second ordinary x) (lower (v ∘ Sum.inl))
        (lower (v ∘ Sum.inr))).coeff (eqIndex i) := by
  have hd := (centre_analytic x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv x v) (by simp)
  have hi := hasDerivAt_pi.mp hd i
  have ht (y : Values k 0) : auxiliaryMap k y i =
      (centre (first y) (second ordinary y)).coeff (eqIndex i) := by
    rw [← auxiliary_centre]
    exact (centerPolynomial_low y i).symm
  simp only [Function.comp_apply, ht, first_along, second_along] at hi
  exact hi.unique (change_coeff _ _ _ _ _)

private theorem change_difference (P S Q T U V : ℂ[X]) :
    change P S U V - change Q T U V = change (P - Q) (S - T) U V := by
  simp only [change, derivative_sub]
  ring

/-- The two pairs of inputs on the right both have degrees strictly below k. -/
theorem auxiliary_derivative_difference (x y v : Values k 0) (i : Var k 0) :
    (fderiv ℂ (auxiliaryMap k) y v - fderiv ℂ (auxiliaryMap k) x v) i =
      (change (lower ((y - x) ∘ Sum.inl)) (lower ((y - x) ∘ Sum.inr))
        (lower (v ∘ Sum.inl)) (lower (v ∘ Sum.inr))).coeff (eqIndex i) := by
  have hp : first y - first x = lower ((y - x) ∘ Sum.inl) := by
    have h := first_along x (y - x) 1
    rw [one_smul, add_comm x (y - x), sub_add_cancel, map_one, one_mul] at h
    exact sub_eq_iff_eq_add'.mpr h
  have hs : second ordinary y - second ordinary x = lower ((y - x) ∘ Sum.inr) := by
    have h := second_along x (y - x) 1
    rw [one_smul, add_comm x (y - x), sub_add_cancel, map_one, one_mul] at h
    exact sub_eq_iff_eq_add'.mpr h
  rw [Pi.sub_apply, auxiliary_derivative_coeff, auxiliary_derivative_coeff,
    ← coeff_sub, change_difference, hp, hs]

private theorem coeff_product_bound {P Q : ℂ[X]} {a b : ℝ} {n : ℕ}
    (hp : ∀ i, i ≤ n → ‖P.coeff i‖ ≤ a) (hq : ∀ i, i ≤ n → ‖Q.coeff i‖ ≤ b) :
    ‖(P * Q).coeff n‖ ≤ ((n:ℝ) + 1) * (a * b) := by
  rw [mul_range]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i ∈ range (n + 1), a * b)
  · refine sum_le_sum fun i hi => ?_
    rw [norm_mul]
    have hi' := hp i (Nat.le_of_lt_succ (mem_range.mp hi))
    exact mul_le_mul hi' (hq _ (Nat.sub_le n i)) (norm_nonneg _) ((norm_nonneg _).trans hi')
  simp

private theorem coeff_x_deriv_bound {P : ℂ[X]} {a : ℝ} {n : ℕ}
    (hp : ∀ i, i ≤ n → ‖P.coeff i‖ ≤ a) :
    ∀ i, i ≤ n → ‖(X * derivative P).coeff i‖ ≤ a * n := by
  intro i hi
  rw [log_deriv_coeff, norm_mul, Complex.norm_natCast]
  exact mul_le_mul (hp i hi) (Nat.cast_le.mpr hi) (by positivity)
    ((norm_nonneg _).trans (hp i hi))

private theorem coeff_change_bound {P S U V : ℂ[X]} {a b : ℝ} {n : ℕ}
    (hp : ∀ i, i ≤ n → ‖P.coeff i‖ ≤ a) (hs : ∀ i, i ≤ n → ‖S.coeff i‖ ≤ a)
    (hu : ∀ i, i ≤ n → ‖U.coeff i‖ ≤ b) (hv : ∀ i, i ≤ n → ‖V.coeff i‖ ≤ b) :
    ‖(change P S U V).coeff n‖ ≤ (2 + 4 * (n:ℝ)) * (n + 1) * a * b := by
  have he : change P S U V = P * U + P * U +
      (S * (X * derivative U) + (X * derivative P) * V -
        (X * derivative S) * U - P * (X * derivative V)) := by
    unfold change
    ring
  rw [he, coeff_add, coeff_add, coeff_sub, coeff_sub, coeff_add]
  have h₀ := coeff_product_bound hp hu
  have h₁ := coeff_product_bound hs (coeff_x_deriv_bound hu)
  have h₂ := coeff_product_bound (coeff_x_deriv_bound hp) hv
  have h₃ := coeff_product_bound (coeff_x_deriv_bound hs) hu
  have h₄ := coeff_product_bound hp (coeff_x_deriv_bound hv)
  apply (norm_add_le _ _).trans
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₀))
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄))).trans_eq ?_
  ring

private theorem lower_bound_coeff (v : Values k 0) (f : Fin k → Var k 0) (i : ℕ) :
    ‖(lower (v ∘ f)).coeff i‖ ≤ ‖v‖ := by
  rw [lower_coeff]
  split
  · exact norm_le_pi_norm _ _
  rw [norm_zero]
  exact norm_nonneg _

private theorem derivative_constant {n : ℕ} (hn : n < 2 * k) :
    (2 + 4 * (n:ℝ)) * (n + 1) ≤ (2 * ((k:ℝ) + 1)) ^ 5 := by
  have h : (n:ℝ) + 1 ≤ 2 * k := by exact_mod_cast hn
  calc
    _ ≤ (2 + 4 * (2 * (k:ℝ))) * (2 * k) := by
      exact mul_le_mul (by linarith) h (by positivity) (by positivity)
    _ ≤ (2 * ((k:ℝ) + 1)) ^ 5 := by
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- A uniform Lipschitz estimate for the differential in the sup norm
on the coefficient arrays. This includes the zero-dimensional fibre. -/
theorem auxiliary_derivative_bound (x y v : Values k 0) :
    ‖fderiv ℂ (auxiliaryMap k) y v - fderiv ℂ (auxiliaryMap k) x v‖ ≤
      (2 * ((k : ℝ) + 1)) ^ 5 * ‖y - x‖ * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [auxiliary_derivative_difference]
  have hi : eqIndex i < 2 * k := (finSumFinEquiv i).isLt.trans_le (by omega)
  refine (coeff_change_bound (n := eqIndex i) (a := ‖y - x‖) (b := ‖v‖)
    (fun j _ => lower_bound_coeff (y - x) Sum.inl j)
    (fun j _ => lower_bound_coeff (y - x) Sum.inr j)
    (fun j _ => lower_bound_coeff v Sum.inl j)
    (fun j _ => lower_bound_coeff v Sum.inr j)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (derivative_constant hi) (norm_nonneg _)) (norm_nonneg _)

end XXZ.Paper93B.Centre
end
