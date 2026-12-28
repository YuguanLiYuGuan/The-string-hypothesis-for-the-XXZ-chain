import XXZ.PhaseFourDetGramShift
import XXZ.PhaseFourDetGramLog
import Mathlib.Algebra.Polynomial.Derivative

/-! Step70_det §§4.1 and 4.3 in the column and row order of Step65.Det.J.
The unselected roots, listed with multiplicities, may coincide. -/
noncomputable section
open Polynomial Finset Matrix Complex
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ}

theorem monic_product (r : Fin b → ℂ) : (monicProduct r).IsMonicOfDegree b := by
  have hm (i : Fin b) : (X-C (r i)).Monic := monic_X_sub_C _
  refine ⟨?_,monic_prod_of_monic _ _ fun i _ => hm i⟩
  rw [monicProduct,natDegree_prod _ _ (fun i _ => (hm i).ne_zero)]
  simp

theorem product_root (r : Fin b → ℂ) (j : Fin b) : (monicProduct r).IsRoot (r j) := by
  simp only [monicProduct,Polynomial.IsRoot,eval_prod,eval_sub,eval_X,eval_C]
  exact prod_eq_zero (mem_univ j) (sub_self _)

/-- The manuscript uses X(w)=sinh²(w/2). Thus vᵢ=wᵢ/2, X'(wᵢ)=sinh(2vᵢ)/2. -/
structure Window (n q b p a : ℕ) where
  count : n=q+b
  η : ℂ
  v : Fin q → ℂ
  r : Fin b → ℂ
  T : ℂ[X]
  γ : Fin p → ℂ
  pairs : OrderPairs p a (2*q)
  enum : Fin (2*q) ≃ Fin q × Bool

namespace Window
variable (w : Window n q b p a)

def root := base ∘ w.v
def speed (j : Fin q) := sinh (2*w.v j)/2
def t (i : Fin q) := w.T.eval (w.root i)
def t' (i : Fin q) := w.T.derivative.eval (w.root i)
def yvals := values w.η w.v ∘ w.enum
def cvals (j : Fin (2*q)) := ((X:ℂ[X])^(2*n)).eval (w.yvals j)
def plus (i : Fin q) := z w.η (w.v i) true
def minus (i : Fin q) := z w.η (w.v i) false
def Q₀ := monicProduct w.r
def P := monicProduct w.yvals

def ui : Fin (n+n) ≃ ((Fin b ⊕ Fin q) ⊕ (Fin q ⊕ Fin b)) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr
    ((finCongr (w.count.trans (Nat.add_comm _ _))).trans finSumFinEquiv.symm)
    ((finCongr w.count).trans finSumFinEquiv.symm))

def vi : Fin (n+n) ≃ (Fin (2*q) ⊕ Fin (2*b)) :=
  (finCongr (show n+n=2*q+2*b by have := w.count;omega)).trans finSumFinEquiv.symm

def uj (q : ℕ) : Fin (2*q) ≃ (Fin q ⊕ Fin q) :=
  (finCongr (two_mul q)).trans finSumFinEquiv.symm

def sourceMatrix : Matrix (Fin (n+n)) (Fin (2*q)) ℂ :=
  (inputMap b w.Q₀ w.root w.speed w.t w.t').submatrix w.ui (uj q)

def targetMatrix : Matrix (Fin (2*q)) (Fin (n+n)) ℂ :=
  (target w.pairs w.γ (2*b) w.yvals w.cvals).submatrix (Equiv.refl _) w.vi

def inputVolume := columns (multiply b q w.Q₀)
def outputVolume := columns (multiply (2*q) (2*b) w.P)
def derivativeFactor := ∏ i, ‖w.speed i‖
def pairFactor := ∏ i, ‖w.γ i‖
def vd := ‖(vandermonde w.root).det‖

def Equations : Prop :=
  ∀ i e, ((X:ℂ[X])^(2*n)).eval (y w.η (w.v i) e) =
    -w.T.eval (base (w.v i))*U w.η w.v w.Q₀ i e

theorem product_c :
    (∏ i, ‖w.cvals i‖) = (center w.η w.v^(2*n))^2 := by
  rw [←both_homogeneous]
  exact pair_scaling w.enum (fun j => ((X:ℂ[X])^(2*n)).eval (values w.η w.v j))

theorem product_v (he : w.Equations) (hr : Function.Injective w.root)
    (hc : center w.η w.v ≠ 0) :
    columns w.sourceMatrix * rows w.targetMatrix =
      w.inputVolume * w.outputVolume * w.derivativeFactor * inside w.v w.T *
        ‖(vandermonde w.yvals).det‖ * w.pairFactor / (center w.η w.v^(2*n))^2 := by
  have ht : ∀ i, w.t i ≠ 0 := (necessary w.v w.Q₀ hc he).1
  rw [sourceMatrix,targetMatrix,
    volumes w.pairs w.γ w.ui (uj q) (Equiv.refl _) w.vi w.Q₀ hr ht w.speed w.t'
      (monic_product w.yvals) w.yvals w.cvals (product_root w.yvals),w.product_c]
  rfl

theorem product_balance (he : w.Equations) (hr : Function.Injective w.root)
    (hc : center w.η w.v ≠ 0) :
    columns w.sourceMatrix * rows w.targetMatrix * boundary w.η w.v *
      Real.sqrt (tailPair w.plus w.minus w.Q₀) * center w.η w.v^(2*n) =
      w.inputVolume * w.outputVolume * w.derivativeFactor * gap w.η w.v *
      w.vd^2 * w.pairFactor :=
  balance hc (w.product_v he hr hc) (homogeneous_cancellation w.enum w.v w.Q₀ he)

def mainTerm := principal n (center w.η w.v) w.vd w.pairFactor (normalized w.plus w.minus w.r)

def remainder := |Real.log (boundary w.η w.v) - Real.log w.derivativeFactor -
    Real.log (gap w.η w.v)|

theorem estimate (he : w.Equations) (hr : Function.Injective w.root)
    (hc : center w.η w.v ≠ 0) (hu : columns w.sourceMatrix ≠ 0)
    (hv : rows w.targetMatrix ≠ 0) {J δ K W : ℝ}
    (hJ : |Real.log J + Real.log (columns w.sourceMatrix) + Real.log (rows w.targetMatrix)| ≤ δ)
    (hA : 0 ≤ Real.log w.inputVolume-q*omittedSum w.r ∧
      Real.log w.inputVolume-q*omittedSum w.r ≤ K)
    (hB : 0 ≤ Real.log w.outputVolume ∧ Real.log w.outputVolume ≤ W) :
    |Real.log J - w.mainTerm| ≤ δ + w.remainder + K + W := by
  obtain ⟨_,hh,ht,_⟩ := necessary w.v w.Q₀ hc he
  exact finite_error w.plus w.minus w.r hu hv hh ht hc (w.product_balance he hr hc) hJ hA hB

end Window
end XXZ.Step70.Volume
