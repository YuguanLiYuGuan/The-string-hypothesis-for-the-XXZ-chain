import XXZ.BetheCandidatePolynomial
import XXZ.FcOrderedSep

/-! Compatibility of the paired-site interpolation variables with (F).
We compare the full numerators, including the scalar prefactors. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step37.FcPairing.Regular
open FcWronskian Bethe Bethe.Candidate
variable {n : ℕ} {η : ℂ} {θ : Fin (2*n) → ℂ}
  {x : Index n → ℂ} {v : Fin n → ℂ} (h : Regular η θ x v)

include h

theorem paired_site_value (u : ℂ) :
    (latticeSitePolynomial θ).eval (cosh (2*u)) =
      2^(2*n)*(site n (cosh η) x).eval (s u) := by
  simp only [latticeSitePolynomial,h.site_eq,eval_prod,eval_sub,eval_C,eval_X,cosh_of_s]
  rw [show (2:ℂ)^(2*n) = ∏ _i : Fin (2*n), (2:ℂ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intros
  ring

theorem paired_root_value (u : ℂ) :
    (rapidityPolynomial η (halfShift η v)).eval (cosh (2*u)) =
      2^n*(Q n x).eval (s u) := by
  have e (i) : 2 * halfShift η v i + η = 2*v i := by unfold halfShift; ring
  simp only [rapidityPolynomial,h.roots,eval_prod,eval_sub,eval_C,eval_X,e,cosh_of_s]
  rw [show (2:ℂ)^n = ∏ _i : Fin n, (2:ℂ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intros
  ring

set_option maxHeartbeats 600000 in
theorem paired_numerator (u : ℂ) (hz : sinh (2*u+η) ≠ 0) :
    (numerator η θ (halfShift η v)).eval (cosh (2*u+η)) =
    (2*sinh η^2)^(2*n) * 2^n * betheNumerator n x η u := by
  have e₁ : sinh (2*u+η) + sinh η = 2*sinh (u+η)*cosh u := by
    have h₁ := sinh_add (u+η) u
    have h₂ := sinh_sub (u+η) u
    rw [show u+η+u=2*u+η by ring] at h₁
    rw [show u+η-u=η by ring] at h₂
    linear_combination h₁ + h₂
  have e₂ : sinh (2*u+η) - sinh η = 2*sinh u*cosh (u+η) := by
    have h₁ := sinh_add (u+η) u
    have h₂ := sinh_sub (u+η) u
    rw [show u+η+u=2*u+η by ring] at h₁
    rw [show u+η-u=η by ring] at h₂
    linear_combination h₁ - h₂
  apply mul_left_cancel₀ hz
  rw [numerator_eval, e₁, e₂, show 2*u+η+η=2*(u+η) by ring, add_sub_cancel_right,
    show 2*u+η-2*η=2*(u-η/2) by ring, show 2*u+η+2*η=2*(u+3*η/2) by ring,
    paired_site_value h,paired_site_value h,paired_root_value h,paired_root_value h,
    betheNumerator,betheD_eq,betheA, mul_pow, ← pow_mul]
  have hn := h.eta
  field_simp

theorem paired_candidate :
    ∃ T : ℂ[X], T.natDegree ≤ 2*n ∧
      ∀ u, TransferSpectralParameterRegular η (halfShift η v) u →
      T.eval (cosh (2*u+η)) =
        siteTransferEigenvalue (2*n) η (halfShift η v) (latticeSitePolynomial θ) u := by
  apply exists_candidate_polynomial
  · have e (i) : 2 * halfShift η v i + η = 2*v i := by unfold halfShift; ring
    intro i j hij
    simp only [e,cosh_of_s] at hij
    apply h.simple
    change s (v i) = s (v j)
    linear_combination hij / 2
  intro i
  have hz : sinh (2 * halfShift η v i + η) ≠ 0 := by
    rw [show 2 * halfShift η v i + η = 2*v i by unfold halfShift; ring]
    exact h.middle i
  have hq : (Q n x).eval (s (v i)) = 0 := by rw [h.Q_eval i,sub_self,zero_mul]
  have hm : sinh (2*v i-η) ≠ 0 := by
    rw [sub_eq_add_neg]
    exact (h.shifted _ (.inr rfl) i).1
  rw [paired_numerator h _ hz,halfShift,betheEquation _ _ _ _ hq h.eta (h.middle i)
    (h.shifted _ (.inl rfl) i).1 hm, mul_zero]

theorem paired_scalar (u : ℂ) (hu : TransferSpectralParameterRegular η (halfShift η v) u) :
    siteTransferEigenvalue (2*n) η (halfShift η v) (latticeSitePolynomial θ) u *
    betheDenominator n x η u = betheNumerator n x η u := by
  have e := numerator_transfer η θ (halfShift η v) u hu
  have hr : (rapidityPolynomial η (halfShift η v)).eval (cosh (2*u+η)) =
      2^n * betheDenominator n x η u := by
    rw [show 2*u+η=2*(u+η/2) by ring, paired_root_value h,betheDenominator]
  rw [hr,paired_numerator h u hu.1, mul_comm (_ ^ (2*n)) (2^n : ℂ),mul_assoc (2^n : ℂ),
    mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ (mul_ne_zero two_ne_zero
      (pow_ne_zero _ h.eta)))] at e
  exact mul_left_cancel₀ (pow_ne_zero n (two_ne_zero : (2:ℂ) ≠ 0))
    (by rw [← e]; ring)

end XXZ.Step37.FcPairing.Regular
