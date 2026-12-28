import XXZ.FcEtaleJacobian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Identification of the formal Jacobian with the complex derivative,
using the product rule on polynomials in the input coordinates. -/

noncomputable section
open Matrix MvPolynomial
namespace XXZ.Step37.WeightedMap

variable {σ : Type} [Fintype σ]

def jacobianAt (f : σ → MvPolynomial σ ℂ) (x : σ → ℂ) : Matrix σ σ ℂ :=
  (jacobian f).map (eval x)

variable (f : σ → MvPolynomial σ ℂ)

theorem jacobian_det_eval [DecidableEq σ] (x : σ → ℂ) :
    eval x (jacobian f).det = (jacobianAt f x).det :=
  (eval x).map_det _

private theorem diff_eval (p : MvPolynomial σ ℂ) (x v : σ → ℂ) :
    DifferentiableAt ℂ (fun y => eval y p) x ∧
    fderiv ℂ (fun y => eval y p) x v = eval x (direction (fun i => C (v i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, derivation_C, map_zero, fderiv_const_apply, _root_.zero_apply]
    exact ⟨differentiableAt_const _, trivial⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨hp.1.add hq.1, ?_⟩
    rw [fderiv_fun_add hp.1 hq.1, _root_.add_apply, hp.2, hq.2]
  | mul_X p i hp =>
    have hi := differentiableAt_apply (𝕜 := ℂ) i x
    simp only [Derivation.leibniz, direction_X, smul_eq_mul, map_add, map_mul, eval_X, eval_C]
    refine ⟨hp.1.mul hi, ?_⟩
    rw [fderiv_fun_mul hp.1 hi, (hasFDerivAt_apply (𝕜 := ℂ) i x).fderiv,
      _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      hp.2]
    rfl

theorem differentiable_eval : Differentiable ℂ (fun y i => eval y (f i)) :=
  fun x => differentiableAt_pi.mpr fun i => (diff_eval (f i) x 0).1

theorem fderiv_eval (x v : σ → ℂ) :
    fderiv ℂ (fun y i => eval y (f i)) x v = jacobianAt f x *ᵥ v := by
  funext i
  have h := congrArg (fun L : (σ → ℂ) →L[ℂ] ℂ => L v)
    (fderiv_apply (differentiable_eval f x) i)
  refine h.symm.trans ((diff_eval (f i) x v).2.trans ?_)
  rw [direction_apply, map_sum]
  simp only [map_mul, eval_C]
  rfl

theorem bijective_fderiv_of_det [DecidableEq σ] (x : σ → ℂ)
    (h : (jacobianAt f x).det ≠ 0) :
    Function.Bijective (fderiv ℂ (fun y i => eval y (f i)) x) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  change Function.Bijective (fun v => fderiv ℂ (fun y i => eval y (f i)) x v)
  simp only [fderiv_eval]
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

end XXZ.Step37.WeightedMap
