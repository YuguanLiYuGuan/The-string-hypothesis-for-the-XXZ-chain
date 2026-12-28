import XXZ.Paper93BCentreExponents

/-!
# Finite products and the mean logarithm of the centre differential

Step 93B §8.5. The index family may list a preimage repeatedly or assign
it an explicit natural multiplicity. Keep the product of resultants visible
until it is identified with a power of the discriminant.
-/

noncomputable section
open Finset Polynomial Lagrange Real
open XXZ.Step65.Det.Isotropic (res res_prod)
namespace XXZ.Paper93B.Centre

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {k : ℕ}
  {P S : α → ℂ[X]} {w : α → ℕ} {z : ι → ℂ}

/-- Determinant in all node variables, holding the nodes fixed. -/
def nodeDet (z : ι → ℂ) (p q : ℂ[X]) : ℂ :=
  (LinearMap.toMatrix' (fderiv ℂ (G z) (nodeValues z p q)).toLinearMap).det

/-- The product defining W when the family is the full fibre with its local lengths. -/
def jacobianProduct (k : ℕ) (P S : α → ℂ[X]) (w : α → ℕ) : ℂ :=
  (Rational.Z k : ℂ) * ∏ a, (coefficientJacobian (P a) (S a) k).det ^ w a

/-- The same normalization applied to the product of resultants. -/
def resultantProduct (k : ℕ) (P S : α → ℂ[X]) (w : α → ℕ) : ℂ :=
  (Rational.Z k : ℂ) * ∏ a, res (P a) (S a) ^ w a

def logDifference (k : ℕ) (P S : α → ℂ[X]) (w : α → ℕ) : ℝ :=
  (log ‖jacobianProduct k P S w‖ - log ‖resultantProduct k P S w‖) / k.centralBinom

theorem empty_products (hp : ∀ a, (P a).IsMonicOfDegree 0) (S : α → ℂ[X]) (w : α → ℕ) :
    jacobianProduct 0 P S w = 1 ∧ resultantProduct 0 P S w = 1 ∧
      logDifference 0 P S w = 0 := by
  have h (a) : P a = 1 := isMonicOfDegree_zero_iff.mp (hp a)
  have hr (a) : res (P a) (S a) = 1 := by rw [h, res_prod monic_one]; simp
  have hz : Rational.Z 0 = 1 := by simp [Rational.Z]
  simp [logDifference, jacobianProduct, resultantProduct, hz, hr, Matrix.det_isEmpty]

private theorem cast_Z_ne_zero (k : ℕ) : (Rational.Z k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Rational.Z_pos k).ne'

theorem resultantProduct_ne_zero (hz : Function.Injective z)
    (hp : ∀ a, (P a).IsMonicOfDegree k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ z) (w : α → ℕ) :
    resultantProduct k P S w ≠ 0 :=
  mul_ne_zero (cast_Z_ne_zero k) (prod_ne_zero_iff.mpr fun a _ =>
    pow_ne_zero _ (centre_res_ne_zero hz (hp a).2 (hf a)))

theorem jacobianProduct_ne_zero {l : ι → ℝ}
    (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hp : ∀ a, (P a).IsMonicOfDegree k) (hs : ∀ a, (S a).degree < k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ (fun i => (l i:ℂ))) (w : α → ℕ) :
    jacobianProduct k P S w ≠ 0 :=
  mul_ne_zero (cast_Z_ne_zero k) (prod_ne_zero_iff.mpr fun a _ =>
    pow_ne_zero _ (centre_jacobian_ne_zero hn hk hl hz (hp a) (hs a) (hf a)))

/-- A nonzero product suffices, even if some weights vanish. -/
theorem logDifference_eq (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : ∀ a, (P a).IsMonicOfDegree k) (hs : ∀ a, (S a).degree < k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ z)
    (hne : jacobianProduct k P S w ≠ 0) :
    logDifference k P S w =
      (∑ a, (w a:ℝ) * log ‖nodeDet z (P a) (S a)‖) / k.centralBinom := by
  have he : ‖jacobianProduct k P S w‖ = ‖resultantProduct k P S w‖ *
      ∏ a, ‖nodeDet z (P a) (S a)‖ ^ w a :=
    product_pointwise hn hk hz hz0 P S w hp hs hf
  have h := norm_ne_zero_iff.mpr hne
  rw [he] at h
  have hnz := right_ne_zero_of_mul h
  rw [logDifference, he, log_mul (left_ne_zero_of_mul h) hnz,
    log_prod (prod_ne_zero_iff.mp hnz), add_sub_cancel_left]
  simp only [log_pow]

theorem logDifference_real {l : ι → ℝ}
    (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hp : ∀ a, (P a).IsMonicOfDegree k) (hs : ∀ a, (S a).degree < k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ (fun i => (l i:ℂ))) (w : α → ℕ) :
    logDifference k P S w =
      (∑ a, (w a:ℝ) * log ‖nodeDet (fun i => (l i : ℂ)) (P a) (S a)‖) / k.centralBinom :=
  logDifference_eq hn hk (Complex.ofReal_injective.comp hz)
    (fun i => Complex.ofReal_ne_zero.mpr (hl.elim (fun h => (h i).ne') (fun h => (h i).ne)))
    hp hs hf (jacobianProduct_ne_zero hn hk hl hz hp hs hf w)

theorem Ystar_nonneg (z : ι → ℂ) (hn : Fintype.card ι = 2*k) (hk : 0 < k) :
    0 ≤ Ystar z hn hk := by
  obtain ⟨⟨i,j⟩,h⟩ := node_pairs hn hk
  exact (norm_nonneg _).trans (Ystar_upper hn hk z i j (mem_offDiag.mp h).2.2)

/-- Upper estimate at a complex perturbation. This norm inequality remains
    valid at a zero of the coefficient determinant. -/
theorem product_upper (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : ∀ a, (P a).IsMonicOfDegree k) (hs : ∀ a, (S a).degree < k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ z) (w : α → ℕ) :
    ‖jacobianProduct k P S w‖ ≤ ‖resultantProduct k P S w‖ *
      ((12 * (k:ℝ) * (1 + Ystar z hn hk))^(2*k))^(∑ a, w a) := by
  rw [jacobianProduct, product_pointwise hn hk hz hz0 P S w hp hs hf]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (upper hn hk hz (hp a) (hs a) (hf a)) _)

/-- The logarithmic bound used for the perturbed polynomial in §8.5.
    The normalization here is exactly the central binomial coefficient. -/
theorem logDifference_upper (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : ∀ a, (P a).IsMonicOfDegree k) (hs : ∀ a, (S a).degree < k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ z)
    (hw : ∑ a, w a = k.centralBinom) (hne : jacobianProduct k P S w ≠ 0) :
    logDifference k P S w ≤
      2*(k:ℝ) * (log (12*k) + log (1 + Ystar z hn hk)) := by
  have hd : (0:ℝ) < k.centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos k)
  have hy := Ystar_nonneg z hn hk
  have hr := norm_ne_zero_iff.mpr (resultantProduct_ne_zero hz hp hf w)
  have h := log_le_log (norm_pos_iff.mpr hne) (product_upper hn hk hz hz0 hp hs hf w)
  rw [hw, log_mul hr (by positivity), log_pow, log_pow, log_mul (by positivity)
    (by positivity), Nat.cast_mul, Nat.cast_ofNat] at h
  rw [logDifference, div_le_iff₀ hd]
  linarith only [h]

theorem Ystar_le (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    {B δ : ℝ} (hd : 0 < δ) (hb : ∀ i, ‖z i‖ ≤ B) (hg : ∀ i j, i ≠ j → δ ≤ ‖z i-z j‖) :
    Ystar z hn hk ≤ B/δ := by
  apply Finset.sup'_le
  rintro ⟨i,j⟩ h
  rw [norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hd
    (hg i j (mem_offDiag.mp h).2.2)).trans (div_le_div_of_nonneg_right (hb i) hd.le)

/-- Apply the upper bound to a perturbation separated by δ from zero and
    from every other node. No nonvanishing assumption on individual factors. -/
theorem logDifference_upper_of_gap (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    {B δ : ℝ} (hd : 0 < δ) (hb : ∀ i, ‖z i‖ ≤ B) (h0 : ∀ i, δ ≤ ‖z i‖)
    (hg : ∀ i j, i ≠ j → δ ≤ ‖z i-z j‖)
    (hp : ∀ a, (P a).IsMonicOfDegree k) (hs : ∀ a, (S a).degree < k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ z)
    (hw : ∑ a, w a = k.centralBinom) (hne : jacobianProduct k P S w ≠ 0) :
    logDifference k P S w ≤ 2*(k:ℝ) * (log (12*k) + log (1 + B/δ)) := by
  have hz0 (i) : z i ≠ 0 := norm_pos_iff.mp (hd.trans_le (h0 i))
  have hz : Function.Injective z := fun i j he => by_contra fun hij =>
    sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le (hg i j hij))) he
  have hy := Ystar_nonneg z hn hk
  refine (logDifference_upper hn hk hz hz0 hp hs hf hw hne).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (log_le_log (by positivity) (add_le_add_right (Ystar_le hn hk hd hb hg) _)) _) (by positivity)

end XXZ.Paper93B.Centre
end
