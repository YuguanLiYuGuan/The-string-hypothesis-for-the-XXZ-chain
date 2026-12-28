import InteriorMoment
import StringsIX.ClusterIXUnits

/-! thermal/03_gibbs.tex:138–142. Integrate the absolute weights over
the interior records and sum over all initial spin configurations.
The final configuration may depend on both the records and the initial
spins. This estimates the scalar integrand before imposing admissibility
and contracting the two exterior records. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Product Step61.Site.Fusion.Spin.Pass
open Gibbs.Centered.Cluster (coefficient)
set_option maxHeartbeats 1200000
variable {d k : ℕ} {R S : ℝ}

private theorem cons_preserving (k : ℕ) :
    MeasurePreserving (fun p : UnrestrictedRecord × (Fin k → UnrestrictedRecord) =>
      Fin.cons p.1 p.2) (law.prod (Measure.pi (fun _ : Fin k => law)))
        (Measure.pi (fun _ : Fin (k+1) => law)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => law) 0).symm
  have he : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => UnrestrictedRecord) 0).symm) =
      (fun p : UnrestrictedRecord × (Fin k → UnrestrictedRecord) => Fin.cons p.1 p.2) := by
    funext p
    exact Fin.insertNth_zero' p.1 p.2
  rwa [he] at h

private theorem product_measurable (k : ℕ) (r : ℝ≥0∞) :
    Measurable (fun B : Fin k → UnrestrictedRecord => ∏ j, weight r (B j)) :=
  Finset.measurable_fun_prod _ fun j _ => (weight_measurable _).comp (measurable_pi_apply j)

theorem product_moment (k : ℕ) (hR : 0 ≤ R) :
    (∫⁻ B : Fin k → UnrestrictedRecord, ∏ j, weight (ENNReal.ofReal R) (B j)
      ∂Measure.pi (fun _ => law)) = (ENNReal.ofReal (Real.exp (2*R)))^k := by
  induction k with
  | zero =>
    rw [Measure.pi_of_empty _ (fun _ => ofBalanced empty), lintegral_dirac]
    simp
  | succ k ih =>
    rw [← (cons_preserving k).lintegral_comp (product_measurable _ _)]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [lintegral_prod_mul (weight_measurable _).aemeasurable
      (product_measurable k _).aemeasurable, moment hR, ih, pow_succ']

private theorem exponential_bound {b z Δ : ℂ} (hs : ‖z‖ + ‖b*Δ‖ ≤ S)
    (a : Bool) (u : Set.Icc (0:ℝ) 1) :
    ‖Complex.exp ((if a then z else 0) - b * Δ * (u.val : ℂ))‖ ≤ Real.exp S := by
  have h1 : ‖(if a then z else (0:ℂ))‖ ≤ ‖z‖ := by split <;> simp
  have h2 : ‖b * Δ * (u.val : ℂ)‖ ≤ ‖b*Δ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg u.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) u.property.2
  rw [Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ((add_le_add h1 h2).trans hs))

private theorem entry_bound (X : Physical d) {b z Δ : ℂ} (hb : ‖b‖ ≤ R)
    (hs : ‖z‖ + ‖b*Δ‖ ≤ S) (x y : Bits d) (u : Fin d → Set.Icc (0:ℝ) 1)
    (B : Fin k → UnrestrictedRecord) :
    ‖X x y * (∏ i, Complex.exp ((if x i then z else 0) - b * Δ * ((u i).val : ℂ))) *
      (∏ j, b ^ (B j).events.length)‖ ≤
        ‖X‖ * (Real.exp S)^d * R ^ (∑ j, (B j).events.length) := by
  have he : (∏ i, ‖Complex.exp ((if x i then z else 0) - b * Δ * ((u i).val : ℂ))‖) ≤
      (Real.exp S)^d := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      exponential_bound hs (x i) (u i))).trans_eq ?_
    simp
  rw [norm_mul, norm_mul, norm_prod, norm_prod]
  simp only [norm_pow, Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul (mul_le_mul (coefficient X x y) he (by positivity) (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)

/-- One matrix entry for each initial configuration. The k unrestricted
records can be the d−1 interior bonds or all d records of a product of d
steps. Each interaction integral u lies in [0,1] for admissible paths. -/
theorem inserted_product_bound (X : Physical d) {b z Δ : ℂ} (hb : ‖b‖ ≤ R)
    (hs : ‖z‖ + ‖b*Δ‖ ≤ S) (hk : k ≤ d)
    (y : Bits d → (Fin k → UnrestrictedRecord) → Bits d)
    (u : Bits d → (Fin k → UnrestrictedRecord) → Fin d → Set.Icc (0:ℝ) 1) :
    (∑ x : Bits d, ∫⁻ B, ENNReal.ofReal
      ‖X x (y x B) * (∏ i, Complex.exp ((if x i then z else 0) -
        b * Δ * ((u x B i).val : ℂ))) * (∏ j, b ^ (B j).events.length)‖
      ∂Measure.pi (fun _ => law)) ≤ ENNReal.ofReal ((2 * Real.exp (S+2*R))^d * ‖X‖) := by
  have hR := (norm_nonneg _).trans hb
  let P := ENNReal.ofReal (‖X‖ * (Real.exp S)^d)
  let Q := ENNReal.ofReal (Real.exp (2*R))
  have hQ : 1 ≤ Q := by
    simpa [Q] using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
      (show 0 ≤ 2 * R by positivity))
  refine le_trans (b := ∑ _ : Bits d, P * Q^d) (Finset.sum_le_sum fun x _ => ?_) ?_
  · refine le_trans ?_ (mul_le_mul_right (pow_le_pow_right₀ hQ hk) P)
    unfold Q
    rw [← product_moment k hR, ← lintegral_const_mul _ (product_measurable _ _)]
    refine lintegral_mono fun B => (ENNReal.ofReal_le_ofReal
      (entry_bound X hb hs x (y x B) (u x B) B)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hR]
    simp only [P, weight, Finset.prod_pow_eq_pow_sum]
  · rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Bits d) = 2^d by simp [Bits],
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    unfold P Q
    apply le_of_eq
    rw [show (2 * Real.exp (S+2*R))^d * ‖X‖ =
      2^d * ((‖X‖ * (Real.exp S)^d) * (Real.exp (2*R))^d) by
        rw [Real.exp_add, mul_pow, mul_pow]; ring,
      ENNReal.ofReal_mul (show (0:ℝ) ≤ 2^d by positivity),
      ENNReal.ofReal_pow (show (0:ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (show 0 ≤ ‖X‖ * (Real.exp S)^d by positivity),
      ENNReal.ofReal_pow (Real.exp_pos (2*R)).le]

#print axioms product_moment
#print axioms inserted_product_bound
end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
