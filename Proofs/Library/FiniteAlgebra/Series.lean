import XXZ.PhaseThreeFractions

/-! Generating function identities in step61_rank, §3.
The coefficient after omitting one node is homogeneous in the old
coefficients and powers of the omitted node. -/
noncomputable section
open Finset PowerSeries
namespace XXZ.Step61.Fixed.Alternant

def series (s : Finset ℝ) : PowerSeries ℝ :=
  ∏ x ∈ s, ((1 + C x * X) * (1 - C x * X)⁻¹)

def coef (k : ℕ) (s : Finset ℝ) : ℝ := coeff k (series s)

theorem coeff_denom (x : ℝ) (k : ℕ) :
    coeff k ((1-C x * X : PowerSeries ℝ)⁻¹) = x^k := by
  induction k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv]
  | succ k ih =>
    have hi := congrArg (coeff (k+1)) (PowerSeries.mul_inv_cancel
      (1-C x * X : PowerSeries ℝ) (by simp))
    rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,coeff_succ_X_mul,coeff_one,
      ite_eq_right (Nat.succ_ne_zero _),ih, sub_eq_zero] at hi
    rw [hi,pow_succ']

private theorem reassemble {R : Type} [CommRing R] (s : Finset ℝ)
    (f g c a : ℝ → R) (hi : ∀ x, g x * f x = 1)
    (he : (∏ x ∈ s, a x) = (∏ x ∈ s, f x) +
        ∑ x ∈ s, c x * ∏ y ∈ s.erase x, f y) :
    (∏ x ∈ s, a x * g x) = 1 + ∑ x ∈ s, c x * g x := by
  have hh (u : Finset ℝ) : (∏ y ∈ u, f y) * (∏ y ∈ u, g y) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun y _ => (mul_comm ..).trans (hi _)
  rw [prod_mul_distrib,he,add_mul,hh,sum_mul]
  refine congrArg (1+·) (sum_congr rfl fun x hx => ?_)
  rw [← prod_erase_mul s g hx,← mul_assoc,mul_assoc (c x),hh,mul_one]

private lemma special {R : Type} [CommRing R] (s : Finset ℝ) (h : 0 ∉ s)
    (c : ℝ →+* R) (T : R) :
    (∏ x ∈ s, (1+c x * T)) = (∏ x ∈ s, (1-c x * T)) +
      ∑ x ∈ s, c (2*x*weight s x) * T * ∏ y ∈ s.erase x, (1-c y * T) := by
  have eq := congrArg (Polynomial.eval₂RingHom c T) (interpolate s h)
  simp only [map_prod,map_add,map_one,map_sum,map_sub,map_mul] at eq
  simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_C] at eq
  simpa only [map_mul] using eq

theorem series_partial (s : Finset ℝ) (h : 0 ∉ s) :
    series s = 1 + ∑ x ∈ s,
        C (2*x*weight s x) * X * (1-C x * X)⁻¹ := by
  apply reassemble s (fun x => 1 - C x * X)
    (fun x => (1 - C x * X)⁻¹) (fun x => C (2*x*weight s x) * X)
    (fun x => 1 + C x * X)
  · exact fun x => PowerSeries.inv_mul_cancel _ (by simp)
  exact special s h C X

theorem coef_pos {k : ℕ} (hk : k ≠ 0) {s : Finset ℝ} (hs : 0 ∉ s) :
    coef k s = 2 * ∑ x ∈ s, x^k * weight s x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [coef,series_partial s hs,map_add,map_sum,coeff_one,
    ite_eq_right (Nat.succ_ne_zero _),zero_add,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_denom,pow_succ]
  ring

theorem coef_singleton_pos (k : ℕ) (x : ℝ) :
    coeff (k+1) ((1+C x * X)*(1-C x * X : PowerSeries ℝ)⁻¹) = 2*x^(k+1) := by
  rw [add_mul,one_mul,map_add,mul_assoc,coeff_C_mul,coeff_succ_X_mul,
    coeff_denom,coeff_denom,pow_succ]
  ring

def scale (i : ℕ) : ℝ := if i = 0 then 1 else 2*(-1:ℝ)^i

theorem coef_erase (k : ℕ) {x : ℝ} {s : Finset ℝ} (hx : x ∈ s) :
    coef k (s.erase x) = ∑ i ∈ range (k+1), scale i * x^i * coef (k-i) s := by
  have e : series (s.erase x) = ((1+C (-x) * X)*(1-C (-x) * X)⁻¹) * series s := by
    rw [series,series,← mul_prod_erase _ _ hx,← mul_assoc]
    rw [map_neg,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
    have hu := PowerSeries.inv_mul_cancel (1+C x * X : PowerSeries ℝ) (by simp)
    have hv := PowerSeries.mul_inv_cancel (1-C x * X : PowerSeries ℝ) (by simp)
    rw [mul_assoc (1-_) _ _,← mul_assoc _ (1+_) _,hu,one_mul,hv,one_mul]
  rw [coef,e,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i ((1+C (-x) * X)*(1-C (-x) * X : PowerSeries ℝ)⁻¹) * coeff j (series s)) k]
  refine sum_congr rfl fun i _ => ?_
  change _ * coef (k-i) s = _
  congr 1
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,scale]
  | succ i =>
    rw [coef_singleton_pos,scale, ite_eq_right (Nat.succ_ne_zero _),neg_eq_neg_one_mul x,
      mul_pow,mul_assoc]
end XXZ.Step61.Fixed.Alternant

