import XXZ.Paper93BCentreJacobian
import XXZ.Paper93BPowers

/-!
# Specialization in the calculation of the centre resultant

We keep the numerator of the two-input map, so that all the polynomial
identities below also make sense at zero. The final limit is taken off zero.
-/

noncomputable section
open Finset Polynomial Filter
open scoped Topology
open XXZ.Step65.Det.Isotropic (res res_dim res_prod res_eq res_factors)
namespace XXZ.Paper93B.Centre

variable {k : ℕ} {P S A B : ℂ[X]}

/-- The numerator x G_{mn} in step 93B. -/
def twoNumerator (m n : ℕ) (x : ℂ) (A B : ℂ[X]) : ℂ[X] :=
  Polynomial.C (x - ((m : ℂ) - n)) * A * B + X * (derivative A * B - A * derivative B)

theorem two_left (m n : ℕ) (x : ℂ) (A B : ℂ[X]) :
    twoNumerator (m+1) n x (X*A) B = X * twoNumerator m n x A B := by
  simp only [twoNumerator, Nat.cast_add, Nat.cast_one, map_sub, map_add, map_one,
    derivative_mul, derivative_X]
  ring

theorem two_right (m n : ℕ) (x : ℂ) (A B : ℂ[X]) :
    twoNumerator m (n+1) x A (X*B) = X * twoNumerator m n x A B := by
  simp only [twoNumerator, Nat.cast_add, Nat.cast_one, map_sub, map_add, map_one,
    derivative_mul, derivative_X]
  ring

theorem two_constant (m n : ℕ) (x : ℂ) (A B : ℂ[X]) :
    (twoNumerator m n x A B).eval 0 =
      (x - ((m:ℂ) - n)) * A.eval 0 * B.eval 0 := by
  simp [twoNumerator]

private theorem res_X (B : ℂ[X]) : res X B = B.eval 0 := by
  rw [res_prod monic_X]
  simp

theorem resultant_left (ha : A.Monic) (B : ℂ[X]) :
    res (X*A) B = B.eval 0 * res A B := by
  unfold res
  rw [natDegree_mul X_ne_zero ha.ne_zero, resultant_mul_left _ _ _ _ le_rfl]
  exact congrArg (· * res A B) (res_X B)

theorem resultant_right (ha : A.Monic) (B : ℂ[X]) :
    res A (X*B) = (-1)^A.natDegree * A.eval 0 * res A B := by
  rw [res_factors ha]
  have h : res A X = (-1)^A.natDegree * A.eval 0 := by
    rw [res, resultant_comm]
    change (-1 : ℂ) ^ (A.natDegree * (X : ℂ[X]).natDegree) * res X A = _
    rw [res_X, natDegree_X, mul_one]
  rw [h]

/-- The substitution B = P + x S in the balanced two-input map. -/
theorem two_balanced (k : ℕ) (x : ℂ) (P S : ℂ[X]) :
    twoNumerator k k x P (P + Polynomial.C x * S) =
      Polynomial.C x * (centre P S + Polynomial.C x * P * S) := by
  simp only [twoNumerator, centre, sub_self, sub_zero, derivative_add, derivative_mul,
    derivative_C, zero_mul, zero_add]
  ring

theorem resultant_balanced (x : ℂ) (hp : P.IsMonicOfDegree k) (S : ℂ[X]) :
    res P (P + Polynomial.C x * S) = x ^ k * res P S := by
  have he : res P (P + Polynomial.C x * S) = res P (Polynomial.C x * S) :=
    res_eq hp.2 fun a ha => by simp [ha]
  rw [he, ← res_dim hp.2 hp.1 (natDegree_C_mul_le _ _), resultant_C_mul_right]
  exact congrArg (x ^ k * ·) (res_dim hp.2 hp.1 le_rfl)

private def exponent (k j : ℕ) := j * (2*k).choose (k-j)

private theorem sign_power (hk : 0 < k)
    (hs : 2 * ∑ j ∈ Icc 1 k, exponent k j = k * k.centralBinom) :
    (-1:ℂ) ^ (k^2 * k.centralBinom / 2) *
      (-1:ℂ) ^ (∑ j ∈ Icc 1 k, exponent k j) = 1 := by
  obtain ⟨c,hc⟩ := Nat.two_dvd_centralBinom_of_one_le hk
  have hsum : (∑ j ∈ Icc 1 k, exponent k j) = k*c := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hs,hc]
    ring
  have hd : k^2 * k.centralBinom / 2 = k^2 * c := by
    rw [hc, show k^2 * (2*c) = 2*(k^2*c) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hd, hsum, ← pow_add, show k^2*c+k*c = k*(k+1)*c by ring]
  exact ((Nat.even_mul_succ_self k).mul_right c).neg_one_pow

private theorem constant_limit (hk : 0 < k)
    (hs : 2 * ∑ j ∈ Icc 1 k, exponent k j = k * k.centralBinom) :
    Tendsto (fun x : ℂ => (-1:ℂ) ^ (k^2 * k.centralBinom / 2) *
      (∏ j ∈ Icc 1 k, (x^2 / (x^2 - (j:ℂ)^2)) ^ exponent k j) /
        x^(k * k.centralBinom)) (𝓝[≠] 0)
      (𝓝 ((∏ j ∈ Icc 1 k, (j:ℂ)^(2 * exponent k j))⁻¹)) := by
  let a : ℂ := (-1:ℂ) ^ (k^2 * k.centralBinom / 2)
  let d : ℂ → ℂ := fun x => ∏ j ∈ Icc 1 k, (x^2 - (j:ℂ)^2) ^ exponent k j
  let p : ℂ := ∏ j ∈ Icc 1 k, (j:ℂ)^(2 * exponent k j)
  have hc : ContinuousAt d 0 := by unfold d; fun_prop
  have h₀ : d 0 = (-1:ℂ) ^ (∑ j ∈ Icc 1 k, exponent k j) * p := by
    rw [← Finset.prod_pow_eq_pow_sum]
    unfold d p
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [pow_mul, ← mul_pow]
    simp
  have h₁ : a * d 0 = p := by
    rw [h₀, ← mul_assoc, show a * _ = 1 from sign_power hk hs, one_mul]
  have hp : p ≠ 0 := prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ <|
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp hj).1)
  have hn : d 0 ≠ 0 := right_ne_zero_of_mul (show a * d 0 ≠ 0 by rw [h₁]; exact hp)
  have ha : a * a = 1 := by
    unfold a
    rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul]
    simp
  have he : a / d 0 = p⁻¹ := by
    rw [← one_div, div_eq_div_iff hn hp, ← h₁, ← mul_assoc, ha]
  have h : Tendsto (fun t => a / d t) (𝓝[≠] 0) (𝓝 (a / d 0)) :=
    (continuousAt_const.div hc hn :
    ContinuousAt (fun t => a / d t) 0).tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto _ _ (𝓝 p⁻¹)
  rw [← he]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  simp only [div_pow, prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← pow_mul, hs]
  change a / d x = a * (x ^ (k*k.centralBinom) / d x) / x ^ (k*k.centralBinom)
  rw [← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx0)]

/-- The constant in the last displayed limit of the resultant calculation.
    This statement computes the limit, without assuming that the norm of the
    resultant has already been reduced to that expression. -/
theorem specialization_constant (hk : 0 < k) :
    Tendsto (fun x : ℂ => (-1:ℂ) ^ (k^2 * k.centralBinom / 2) *
      (∏ j ∈ Icc 1 k, (x^2 / (x^2 - (j:ℂ)^2)) ^ (j*(2*k).choose (k-j))) /
        x^(k * k.centralBinom)) (𝓝[≠] 0)
      (𝓝 ((Rational.Z k : ℂ)⁻¹)) := by
  have hs : 2 * ∑ j ∈ Icc 1 k, exponent k j = k * k.centralBinom := by
    rw [← Rational.sum_powers, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc ..).symm
  simpa only [Rational.Z, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast,
    exponent, mul_assoc] using constant_limit hk hs

open Lagrange

/-- Multiply the pointwise identity with any given finite multiplicities.
    Identifying the resultant product with a discriminant is a separate step. -/
theorem product_pointwise {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {z : ι → ℂ} (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (P S : α → ℂ[X]) (w : α → ℕ)
    (hp : ∀ a, (P a).IsMonicOfDegree k) (hs : ∀ a, (S a).degree < k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ z) :
    ‖(Rational.Z k : ℂ) * ∏ a, (coefficientJacobian (P a) (S a) k).det ^ w a‖ =
      ‖(Rational.Z k : ℂ) * ∏ a, (res (P a) (S a)) ^ w a‖ *
      ∏ a, ‖(LinearMap.toMatrix'
        (fderiv ℂ (G z) (nodeValues z (P a) (S a))).toLinearMap).det‖ ^ w a := by
  simp only [norm_mul, Complex.norm_prod, norm_pow, mul_assoc]
  rw [← Finset.prod_mul_distrib]
  apply congrArg (_ * ·)
  refine prod_congr rfl fun a _ => ?_
  rw [(centre_jacobian hn hk hz hz0 (hp a) (hs a) (hf a)).2, mul_pow]

end XXZ.Paper93B.Centre
end
