import XXZ.PhaseThreeMinors
import XXZ.FcComplete

/-! The rows of the homogeneous linear system on the coefficients
of Q. Scalar transfer values are used only on one simultaneous
eigenvector at a time. -/
noncomputable section
open Matrix Complex Polynomial Finset
namespace XXZ.Step60.Fusion
open Step33 Step37 FcWronskian
variable {n : ℕ}

def rowValue (η u τ A D : ℂ) (j : ℕ) :=
  τ * (s (u+η/2))^j - (A * (s (u-η/2))^j + D * (s (u+3*η/2))^j)

def rowOp (η u : ℂ) (T : FcMat n) (A D : ℂ) (j : ℕ) : FcMat n :=
  s (u+η/2) ^ j • T -
  (A * (s (u-η/2))^j + D * (s (u+3*η/2))^j) • (1 : FcMat n)

theorem rowOp_eigen (η u τ A D : ℂ) (T : FcMat n) (v : Word n → ℂ)
    (he : T *ᵥ v = τ • v) (j : ℕ) :
    rowOp η u T A D j *ᵥ v = rowValue η u τ A D j • v := by
  rw [rowOp,rowValue,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,he,smul_smul,sub_smul,
    mul_comm τ]

def evalCoeffs (c : Fin (n+1) → ℂ) (z : ℂ) := ∑ j, c j * z ^ j.val

theorem row_sum (η u τ A D : ℂ) (c : Fin (n+1) → ℂ) :
    ∑ j, rowValue η u τ A D j.val * c j =
      τ * evalCoeffs c (s (u+η/2)) -
      (A * evalCoeffs c (s (u-η/2)) + D * evalCoeffs c (s (u+3*η/2))) := by
  simp only [evalCoeffs,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold rowValue;ring

def normDen (n : ℕ) (η u : ℂ) := sinh (2*u+η) * sinh η^(2*(2*n))
def sitePower (θ : FcSite n) (v : ℂ) := ∏ i, (s v - s (θ i))
def numeratorA (θ : FcSite n) (η u : ℂ) := 2 * sinh (u+η) * cosh u * sitePower θ (u+η)
def numeratorD (θ : FcSite n) (η u : ℂ) := 2 * sinh u * cosh (u+η) * sitePower θ u

def siteRow (θ : FcSite n) (η u : ℂ) (j : Fin (n+1)) :=
  rowOp η u (normDen n η u • Bethe.inhomogeneousSectorTransfer (2*n) n η θ u)
    (numeratorA θ η u) (numeratorD θ η u) j.val

theorem den_ne (n : ℕ) {η : ℝ} (hη : 0 < η) (u : FcParameter) :
    normDen n η u.val ≠ 0 := by
  have h (r : ℝ) (hr : 0 < r) : sinh r ≠ 0 := by
    rw [← ofReal_sinh,ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hr).ne'
  apply mul_ne_zero _ (pow_ne_zero _ (h η hη))
  convert h (2*u.val+η) (by have := u.property; positivity) using 2
  push_cast
  rfl

theorem eigen_recurrence {η : ℝ} (hη : 0 < η) {θ : FcSite n} {w : Index n → ℂ}
    (hw : mapCoeff n (cosh η) w = fcSiteCoordinates n θ)
    (u : FcParameter) (τ : ℂ)
    (ht : τ * betheDenominator n w η u.val = betheNumerator n w η u.val) :
    ∑ j : Fin (n+1), rowValue η u.val (normDen n η u.val * τ)
      (numeratorA θ η u.val) (numeratorD θ η u.val) j.val * (Q n w).coeff j.val = 0 := by
  have eq (y : ℂ) : evalCoeffs (n := n) (fun j => (Q n w).coeff j.val) y =
      (Q n w).eval y := by
    rw [eval_eq_sum_range' (show (Q n w).natDegree < n+1 by rw [(Q_leading _ _).2];omega),
      ← Fin.sum_univ_eq_sum_range]
    rfl
  have e (y : ℂ) : (site n (cosh η) w).eval (s y) = sitePower θ y := by
    simp only [(fcSiteCoordinates_iff n θ _ _).mp hw,eval_prod,eval_sub,eval_X,eval_C,
      sitePower,s]
  rw [row_sum,eq,eq,eq]
  rw [betheDenominator,betheNumerator,betheD_eq,betheA,e,e] at ht
  change τ * _ = numeratorA θ η u.val / normDen n η u.val * _ +
    numeratorD θ η u.val / normDen n η u.val * _ at ht
  have hd := den_ne n hη u
  rw [mul_assoc,ht,mul_add,← mul_assoc,← mul_assoc (normDen _ _ _),
    mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd,sub_self]

end XXZ.Step60.Fusion

