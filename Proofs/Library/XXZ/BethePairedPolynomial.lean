import XXZ.BetheFusedSpectrum

/-! Polynomial in the crossing variable for the paired sites.
Adapted from ../lean/XXZ/BethePairedPolynomial.lean. -/

noncomputable section
open Complex Polynomial Finset XXZ.BetheFusion.FusedVector
namespace XXZ.Bethe

def singletPolynomial {m : ℕ} (η : ℂ) (A : Fin m → ℂ) : ℂ[X] :=
  C (2/(4^m*sinh η^(4*m))) * ∏ i,
    ((X-C (crossingVariable η (A i-η)))*(X-C (crossingVariable η (A i+η))))

theorem eval_singletPolynomial {m : ℕ} (η u : ℂ) (A : Fin m → ℂ) :
    (singletPolynomial η A).eval (crossingVariable η u)=2*scatterWeight η u m A/sinh η^(4*m) := by
  have each (i : Fin m) :
      (crossingVariable η u-crossingVariable η (A i-η))*(crossingVariable η u-crossingVariable η (A i+η)) =
      4*(inWeight η u (A i)*outWeight η u (A i)) := by
    rw [crossing_difference,crossing_difference]
    simp only [inWeight,outWeight,show u+(A i-η)+η=u+A i by ring,
      show u-(A i-η)=u-A i+η by ring,show u+(A i+η)+η=u+A i+η+η by ring,
      show u-(A i+η)=u-A i-η by ring]
    ring
  simp only [singletPolynomial,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  simp_rw [each]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←scatterWeight_prod]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  calc
    _ = 2 * scatterWeight η u m A * (sinh η ^ (4*m))⁻¹ * ((4^m : ℂ)⁻¹ * 4^m) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (4 : ℂ) ≠ 0)),mul_one]

theorem singletPolynomial_degree {m : ℕ} (η : ℂ) (A : Fin m → ℂ) :
    (singletPolynomial η A).natDegree ≤ 2*m := by
  apply (natDegree_mul_le ..).trans
  simp only [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  simp only [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,
    Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem singlet_peripheral_zeros {m : ℕ} (η : ℂ) (A : Fin m → ℂ) (i : Fin m) :
    (singletPolynomial η A).eval (crossingVariable η (A i-η))=0 ∧
    (singletPolynomial η A).eval (crossingVariable η (A i+η))=0 := by
  constructor <;> simp only [singletPolynomial,eval_mul,eval_C,eval_prod,eval_sub,eval_X] <;>
    apply mul_eq_zero_of_right <;> apply prod_eq_zero (mem_univ i) <;> simp

theorem singlet_center_ne_zero {m : ℕ} {η : ℂ} (hη : sinh η≠0) (A : Fin m → ℂ) (i : Fin m)
    (h : ∀ j, crossingVariable η (A i)≠crossingVariable η (A j-η) ∧
      crossingVariable η (A i)≠crossingVariable η (A j+η)) :
    (singletPolynomial η A).eval (crossingVariable η (A i))≠0 := by
  simp only [singletPolynomial,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  apply mul_ne_zero (div_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hη)))
  exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (sub_ne_zero.mpr (h j).1) (sub_ne_zero.mpr (h j).2)

theorem singletPolynomial_physical {m : ℕ} {η : ℂ} (hη : sinh η≠0) (A : Fin m → ℂ) :
    ∃ v : Sector (2*m) m → ℂ, v≠0 ∧ ∀ u : ℂ,
      (inhomogeneousSectorTransfer (2*m) m η (pairShifts (siteOrder m) η A) u).mulVec v =
        (singletPolynomial η A).eval (crossingVariable η u) • v := by
  simpa only [eval_singletPolynomial] using halfFilled_singlet_eigenvector hη A

theorem singletPolynomial_candidate {m : ℕ} {η : ℂ} (hη : sinh η≠0) (A : Fin m → ℂ)
    (u : ℂ) (hu : TransferSpectralParameterRegular η A u) :
    (singletPolynomial η A).eval (crossingVariable η u)=siteTransferEigenvalue (2*m) η A
      (latticeSitePolynomial (pairShifts (siteOrder m) η A)) u := by
  rw [eval_singletPolynomial,siteTransferEigenvalue_paired hη A hu]

end XXZ.Bethe
