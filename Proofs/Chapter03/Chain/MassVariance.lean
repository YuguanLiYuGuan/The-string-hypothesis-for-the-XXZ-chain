import Invert

/-! Finite-volume number fluctuations. The field couples to M-L/2.
One differentiation gives its mean, and in the derivative of Z'/Z the
constant shift L/2 drops out. We use Mathlib 4.36.0 (Apache-2.0,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842), HasDerivAt.fun_sum, .cexp
and .fun_div, and the sector traces and probabilities in Invert. -/
noncomputable section
open MeasureTheory Finset
open scoped Real Classical
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product Step61.Site.Fusion.Spin.Pass Bethe

/-- Variance of the number of down spins in the free-end Gibbs state. -/
def massVariance (b Δ z : ℝ) (L : ℕ) : ℝ :=
  (∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * (m : ℝ)^2) -
    (∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * (m : ℝ))^2

theorem massVariance_shift (b Δ z : ℝ) (L : ℕ) (a : ℝ) :
    massVariance b Δ z L =
      (∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * ((m : ℝ)-a)^2) -
        (∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * ((m : ℝ)-a))^2 := by
  let p := fun m => mass m (freeExponent b z Δ L)
  have ht : ∑ m ∈ range (L+1), p m = 1 := mass_total (free_self _ _ _ _)
  have h1 : (∑ m ∈ range (L+1), p m * ((m : ℝ)-a)) =
      (∑ m ∈ range (L+1), p m * (m : ℝ)) - a := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,ht,one_mul]
  have h2 : (∑ m ∈ range (L+1), p m * ((m : ℝ)-a)^2) =
      (∑ m ∈ range (L+1), p m * (m : ℝ)^2) -
        (∑ m ∈ range (L+1), p m * (m : ℝ)) * (2*a) + a^2 := by
    have he (m : ℕ) : p m * ((m : ℝ)-a)^2 =
        p m * (m : ℝ)^2 - p m * (m : ℝ) * (2*a) + p m * a^2 := by ring
    simp_rw [he]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,ht,one_mul]
  change _ = (∑ m ∈ range (L+1), p m * ((m : ℝ)-a)^2) -
    (∑ m ∈ range (L+1), p m * ((m : ℝ)-a))^2
  rw [h1,h2]
  unfold massVariance p
  ring

theorem massVariance_sq (b Δ z : ℝ) (L : ℕ) :
    let μ := ∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * (m : ℝ)
    massVariance b Δ z L =
      ∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * ((m : ℝ)-μ)^2 := by
  intro μ
  rw [massVariance_shift b Δ z L μ]
  have h : (∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * ((m : ℝ)-μ)) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,mass_total (free_self _ _ _ _),one_mul]
    exact sub_self μ
  rw [h,zero_pow (by decide : 2 ≠ 0),sub_zero]

theorem massVariance_nonneg (b Δ z : ℝ) (L : ℕ) : 0 ≤ massVariance b Δ z L := by
  rw [massVariance_sq]
  exact sum_nonneg fun m _ => mul_nonneg (mass_nonneg (free_self _ _ _ _) m) (sq_nonneg _)

/-- The unnormalized moment with complex field. -/
def fieldMoment (b Δ : ℝ) (L q : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ range (L+1), (sectorZ m (freeExponent b 0 Δ L) : ℂ) *
    Complex.exp (w * ((m : ℂ) - L/2)) * ((m : ℂ) - L/2)^q

theorem fieldMoment_zero (b Δ : ℝ) (L : ℕ) :
    fieldMoment b Δ L 0 = complexFreeZ b Δ L := by
  funext w
  simp [fieldMoment,complexFreeZ]

theorem fieldMoment_deriv (b Δ : ℝ) (L q : ℕ) (w : ℂ) :
    HasDerivAt (fieldMoment b Δ L q) (fieldMoment b Δ L (q+1) w) w := by
  unfold fieldMoment
  refine HasDerivAt.fun_sum fun m _ => ?_
  let d : ℂ := (m : ℂ) - L/2
  have h := ((((hasDerivAt_id' w).mul_const d).cexp.const_mul
    (sectorZ m (freeExponent b 0 Δ L) : ℂ)).mul_const (d ^ q))
  refine h.congr_deriv ?_
  dsimp only [d]
  ring

theorem fieldMoment_div (b Δ z : ℝ) (L q : ℕ) :
    fieldMoment b Δ L q z / complexFreeZ b Δ L z =
      ((∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) *
        ((m : ℝ) - L/2)^q : ℝ) : ℂ) := by
  rw [fieldMoment,complexFreeZ_real,sum_div,Complex.ofReal_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mass_sectorZ,sectorZ_field b Δ z L m]
  push_cast
  rw [div_mul_eq_mul_div]

theorem complexFreeZ_deriv (b Δ : ℝ) (L : ℕ) :
    deriv (complexFreeZ b Δ L) = fieldMoment b Δ L 1 := by
  rw [← fieldMoment_zero]
  exact funext fun w => (fieldMoment_deriv b Δ L 0 w).deriv

theorem complexFreeZ_logDeriv (b Δ z : ℝ) (L : ℕ) :
    deriv (complexFreeZ b Δ L) z / complexFreeZ b Δ L z =
      ((∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) *
        ((m : ℝ) - L/2) : ℝ) : ℂ) := by
  rw [complexFreeZ_deriv,fieldMoment_div]
  simp only [pow_one]

theorem massVariance_eq_logDeriv (b Δ z : ℝ) (L : ℕ) :
    deriv (fun w => deriv (complexFreeZ b Δ L) w / complexFreeZ b Δ L w) (z : ℂ) =
      (massVariance b Δ z L : ℂ) := by
  have hZ : complexFreeZ b Δ L z ≠ 0 := by
    rw [complexFreeZ_real]
    exact Complex.ofReal_ne_zero.mpr (partition_pos (free_self _ _ _ _)).ne'
  have h0 := fieldMoment_deriv b Δ L 0 z
  rw [fieldMoment_zero] at h0
  have h1 := fieldMoment_deriv b Δ L 1 z
  rw [complexFreeZ_deriv,(h1.fun_div h0 hZ).deriv]
  calc
    _ = fieldMoment b Δ L 2 z / complexFreeZ b Δ L z -
          (fieldMoment b Δ L 1 z / complexFreeZ b Δ L z)^2 := by
      field_simp
    _ = _ := by
      rw [fieldMoment_div,fieldMoment_div,massVariance_shift b Δ z L ((L : ℝ)/2)]
      simp only [pow_one,Complex.ofReal_sub,Complex.ofReal_pow]

end XXZ.AnnalsGibbs.Original
