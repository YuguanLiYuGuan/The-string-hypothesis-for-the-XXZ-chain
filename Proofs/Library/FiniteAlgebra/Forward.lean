import XXZ.PhaseThreeBridge
import XXZ.FcRank
import XXZ.Step37TransferPoly

/-! Step 14. Match the coefficients used for the local inversion with
the polynomial in t having entries over ℚ[x]. -/
noncomputable section
open Polynomial Complex Matrix
namespace XXZ.Step37.Reduce
open Step33
variable {n : ℕ} {η : ℝ}

def sitePoly (n : ℕ) (x : ℂ) :=
  (transferPoly n).map (Polynomial.map (eval₂RingHom (algebraMap ℚ ℂ) x))

theorem sitePoly_eval (n : ℕ) (x t c : ℂ) (h : c^2 = 1-x*t+t^2) :
    (sitePoly n x).map (evalRingHom t) = transfer (L:=2*n) (M:=n) 1 t c := by
  rw [← tr_transferPoly_ev x t c h]
  ext i j
  simp only [sitePoly,Matrix.map_apply,coe_evalRingHom,eval_map,tr_ev_apply]

def Matches (n : ℕ) (η : ℝ) (B : ℕ → Matrix (Word n) (Word n) ℂ) : Prop :=
  ∀ u : ℝ, 0 < u →
    let t := sinh (u:ℂ) / sinh ((u:ℂ) + η)
    (forward (2*n) (2*cosh η) B).map (evalRingHom t) =
      ((kappa (2*cosh η)).eval t) ^ (2*n) • Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u

variable {B : ℕ → Matrix (Word n) (Word n) ℂ}

theorem Matches.poly_eq (h : Matches n η B) (hη : 0 < η) :
    forward (2*n) (2*cosh η) B = sitePoly n (2*cosh η) := by
  refine Matrix.ext fun i j => ?_
  apply eq_of_infinite_eval_eq
  apply ((fc_infinite_t hη).image (Complex.ofReal_injective.injOn)).mono
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  have h₁ : sinh (η:ℂ) ≠ 0 := by
    rw [← ofReal_sinh,ofReal_ne_zero]; exact (Real.sinh_pos_iff.mpr hη).ne'
  have h₂ : sinh ((u:ℂ)+η) ≠ 0 := by
    rw [← ofReal_add,← ofReal_sinh,ofReal_ne_zero]; exact (Real.sinh_pos_iff.mpr (add_pos hu hη)).ne'
  let c := sinh (η:ℂ) / sinh ((u:ℂ)+η)
  let z := sinh (u:ℂ) / sinh ((u:ℂ)+η)
  have hc : c^2 = 1 - 2*cosh (η:ℂ)*z+z^2 := by
    unfold c z
    field_simp
    rw [sinh_add]
    linear_combination (sinh (u:ℂ))^2 * cosh_sq_sub_sinh_sq (η:ℂ) -
      (sinh (η:ℂ))^2 * cosh_sq_sub_sinh_sq (u:ℂ)
  have hk : eval z (kappa (2*cosh (η:ℂ))) = c^2 := by simp [kappa,hc]
  have ha : c * (sinh ((u:ℂ)+η)/sinh η) = 1 := by unfold c; field_simp
  have hb : c * (sinh (u:ℂ)/sinh η) = z := by unfold c z; field_simp
  have hm : (forward (2*n) (2*cosh η) B).map (evalRingHom z) =
      (sitePoly n (2*cosh η)).map (evalRingHom z) := by
    rw [h u hu,hk,sitePoly_eval _ _ _ _ hc,← transfer_eq_inhomogeneous,← pow_mul,
      ← transfer_scale,ha,hb,mul_one]
  change eval _ _ = eval _ _
  rw [ofReal_div,ofReal_sinh,ofReal_sinh,ofReal_add]
  exact congrArg (fun T => T i j) hm

theorem Matches.coeff_eq (h : Matches n η B) (hη : 0 < η) :
    forwardCoeff (2*n) (2*cosh η) B = fun j =>
      (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) (2*cosh η)) := by
  funext j
  ext i k
  simp only [forwardCoeff, h.poly_eq hη, sitePoly, Matrix.map_apply, coeff_map, transferCoeff]

theorem Matches.first (h : Matches n η B) (hη : 0 < η) (hn : 1 ≤ n) :
    ∃ c : ℂ, B 0 = c • 1 := by
  have e := congrFun (h.coeff_eq hη) 0
  rw [forwardCoeff_eq, Finset.sum_eq_single 0, transferCoeff_zero n hn] at e
  · refine ⟨2,?_⟩
    have H : (X ^ (0:ℕ) * kappa (2*cosh η) ^ (2*n-0)).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]; simp [kappa]
    rw [H,one_smul] at e
    rw [e]
    ext a b
    by_cases hab : a = b <;> simp [hab]
  · intro i hi h0
    rw [coeff_X_pow_mul',ite_eq_right (by omega),zero_smul]
  · simp

theorem Matches.commute (h : Matches n η B) (hη : 0 < η) :
    ∀ i j, Commute (forwardCoeff (2*n) (2*cosh η) B i) (forwardCoeff (2*n) (2*cosh η) B j) := by
  intro i j
  rw [h.coeff_eq hη]
  show _ * _ = _ * _
  rw [← Matrix.map_mul,← Matrix.map_mul,(coeffCommute_all n i j).eq]

end XXZ.Step37.Reduce
