import XXZ.PhaseThreeForward
import XXZ.PhaseThreeEnd

/-! The highest coefficient in the crossing expansion is fixed by
evaluation at the nonzero zero of κ. -/
noncomputable section
open Polynomial Complex Finset Matrix
namespace XXZ.Step37.Reduce
open Step33
variable {n : ℕ} {η : ℝ} {B : ℕ → Matrix (Word n) (Word n) ℂ}

private theorem forward_last {ι : Type*} (L : ℕ) (x z : ℂ) (B : ℕ → Matrix ι ι ℂ)
    (hz : eval z (kappa x) = 0) :
    (forward L x B).map (evalRingHom z) = (z^L) • B L := by
  ext s t
  simp only [forward, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    coe_evalRingHom, eval_finsetSum, eval_mul,eval_pow,eval_X,eval_C,hz]
  rw [sum_eq_single L]
  · simp
  · intro i hi hn
    have hi' : i < L+1 := mem_range.mp hi
    rw [zero_pow (by omega : L-i ≠ 0),mul_zero,zero_mul]
  · simp

theorem Matches.last (h : Matches n η B) (hη : 0 < η) :
    ∃ c : ℂ, B (2*n) = c • 1 := by
  let z := exp (-(η:ℂ))
  have hn : z ≠ 0 := exp_ne_zero _
  have e : 1 - (2 * cosh (η:ℂ))*z + z^2 = 0 := by
    rw [two_cosh]
    unfold z
    rw [add_mul,← exp_add,add_neg_cancel,exp_zero]
    ring
  have ez : eval z (kappa (2 * cosh (η:ℂ))) = 0 := by
    simpa only [kappa,eval_add,eval_sub,eval_one,eval_mul,eval_pow,eval_X,eval_C] using e
  have hh := forward_last (2*n) (2*cosh (η:ℂ)) z B ez
  rw [h.poly_eq hη,sitePoly_eval n (2*cosh η) z 0 (by rw [e]; norm_num),transfer_no_flip] at hh
  exact ⟨2,(smul_right_injective _ (pow_ne_zero (2*n) hn)) (by
    change z^(2*n) • B (2*n) = z^(2*n) • ((2:ℂ) • 1)
    rw [←hh,smul_smul,mul_comm (2:ℂ)])⟩

theorem Matches.short (h : Matches n η B) (hη : 0 < η) (hn : 1 ≤ n)
    (hi : IsInversion (2*n) (2*cosh η) B) :
    (fcAlgebra n (2*cosh η)).toSubmodule ≤ shortSpan (2*n) (2*n)
      (fun j => (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) (2*cosh η))) := by
  have h' := hi.adjoin_forwardCoeff_le (h.first hη hn) (h.last hη) (h.commute hη)
  rw [h.coeff_eq hη] at h'
  exact h'

end XXZ.Step37.Reduce
