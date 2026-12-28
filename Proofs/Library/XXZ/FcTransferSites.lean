import XXZ.FcSiteInterpolation

/-! Scalar factors and regularity for the separated-site argument
in step37_review §6.2. These are the corresponding statements of
BetheOnShellPhysical, BethePairedPolynomial, BetheTransferEnergy and
BetheSiteTransferEigenvalue from the earlier Lean project. -/

noncomputable section
open Complex Polynomial Finset
namespace XXZ.Bethe

def TransferSpectralParameterRegular {m : ℕ} (η : ℂ) (A : Fin m → ℂ) (u : ℂ) : Prop :=
  sinh (2*u+η) ≠ 0 ∧ cosh u ≠ 0 ∧ cosh (u+η) ≠ 0 ∧
    ∀ i, sinh (A i-u)≠0 ∧ sinh (A i+η+u)≠0 ∧ sinh (u+(A i+η))≠0 ∧ sinh (u-A i)≠0

def crossingVariable (η u : ℂ) := cosh (2*u+η)

theorem crossing_difference (η u v : ℂ) :
    crossingVariable η u-crossingVariable η v = 2*sinh (u+v+η)*sinh (u-v) := by
  have h : 2*u+η=(u+v+η)+(u-v) := by ring
  have h' : 2*v+η=(u+v+η)-(u-v) := by ring
  unfold crossingVariable
  rw [h,h',cosh_add (u+v+η) (u-v),cosh_sub (u+v+η) (u-v)]
  ring

theorem transferRootFirst_zero {A η : ℂ} (ha : sinh A≠0) (hb : sinh (A+η)≠0) :
    transferRootFirst A η 0=1 := by simp [transferRootFirst,ha,hb,mul_comm]

theorem transferSiteFactor_product {L : ℕ} (η y : ℂ) (δ : Fin L → ℂ) :
    transferSiteFactor L η (∏ j, (X-C (cosh (2*δ j)))) y =
      ∏ j, (sinh (y+δ j)*sinh (y-δ j)/sinh η^2) := by
  have pair (b : ℂ) : cosh (2*y)-cosh (2*b)=2*(sinh (y+b)*sinh (y-b)) := by
    have p := cosh_add (y+b) (y-b)
    have n := cosh_sub (y+b) (y-b)
    rw [show (y+b)+(y-b)=2*y by ring] at p
    rw [show (y+b)-(y-b)=2*b by ring] at n
    linear_combination p-n
  simp only [transferSiteFactor,eval_prod,eval_sub,eval_X,eval_C,pair,prod_mul_distrib,
    prod_div_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow]
  by_cases h : sinh η=0
  · by_cases e : L=0
    · subst L; simp
    · simp [h,zero_pow e]
  · rw [mul_div_mul_left _ _ (pow_ne_zero L (by norm_num : (2:ℂ)≠0))]

end XXZ.Bethe
