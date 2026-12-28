import XXZ.BetheInhomogeneousTransfer
import XXZ.FcPermuteAnalytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Analytic dependence of the normalized double row on analytic
variations of the shifts and the spectral parameter. -/

noncomputable section
open scoped Matrix.Norms.Operator
namespace XXZ.Step37
open Bethe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section
variable {I : Type*} [DecidableEq I] {u : E → ℂ} {z : E}

private theorem localR_analyticAt (i j : I) (η : ℂ) (hu : AnalyticAt ℂ u z)
    (w : E → SpinAmplitudes I) (hw : ∀ x, AnalyticAt ℂ (fun t => w t x) z) (x : I → Bool) :
    AnalyticAt ℂ (fun t => localR i j η (u t) (w t) x) z := by
  by_cases h : x i = x j
  · simp only [localR, ite_eq_left h, div_eq_mul_inv]
    exact ((Complex.analyticAt_sinh.comp
      (hu.add analyticAt_const)).mul analyticAt_const).mul (hw x)
  · simp only [localR, ite_eq_right h, swapSpin, div_eq_mul_inv]
    exact (((Complex.analyticAt_sinh.comp hu).mul analyticAt_const).mul (hw x)).add (hw _)

private theorem row_analyticAt (i : I) (η : ℂ) (bs : List I)
    (δ : E → I → ℂ) (hδ : ∀ j, AnalyticAt ℂ (fun t => δ t j) z)
    (hu : AnalyticAt ℂ u z) (w : E → SpinAmplitudes I)
    (hw : ∀ x, AnalyticAt ℂ (fun t => w t x) z) (x : I → Bool) :
    AnalyticAt ℂ (fun t => inhomogeneousSpinRow i η (δ t) bs (u t) (w t) x) z := by
  induction bs generalizing w x with
  | nil => exact hw x
  | cons j bs ih =>
    let v := fun t => localR i j η (u t + δ t j) (w t)
    have hv : ∀ x, AnalyticAt ℂ (fun t => v t x) z :=
      localR_analyticAt i j η (hu.add (hδ j)) w hw
    exact localR_analyticAt i j η (hu.sub (hδ j))
      (fun t => inhomogeneousSpinRow i η (δ t) bs (u t) (v t)) (ih v hv) x

end

variable {L : ℕ} (M : ℕ) (η : ℂ)
section
variable {δ : E → Fin L → ℂ} {u : E → ℂ} {z : E}

theorem fcTransfer_entry_analyticAt (hδ : AnalyticAt ℂ δ z) (hu : AnalyticAt ℂ u z)
    (s r : Sector L M) :
    AnalyticAt ℂ (fun t => inhomogeneousSectorTransfer L M η (δ t) (u t) s r) z := by
  have hs : ∀ j : Option (Fin L), AnalyticAt ℂ (fun t => Option.elim' 0 (δ t) j) z := by
    rintro (_|j)
    · exact analyticAt_const
    · exact ((ContinuousLinearMap.proj j).analyticAt _).comp hδ
  have h (b : Bool) := row_analyticAt none η ((List.ofFn (id : Fin L → Fin L)).map some)
    (fun t => Option.elim' 0 (δ t)) hs hu (fun _ => auxKet b (basisAmplitude r))
    (fun _ => analyticAt_const) (addAux b (sectorBits s))
  exact (h false).add (h true)

end

theorem fcTransfer_analyticAt {δ : ℂ → Fin L → ℂ} {u : ℂ → ℂ} {z : ℂ}
    (hδ : AnalyticAt ℂ δ z) (hu : AnalyticAt ℂ u z) :
    AnalyticAt ℂ (fun t => inhomogeneousSectorTransfer L M η (δ t) (u t)) z :=
  matrix_analyticAt_of_entries (fcTransfer_entry_analyticAt M η hδ hu)

theorem fcTransfer_continuous (u : ℂ) :
    Continuous (fun δ => inhomogeneousSectorTransfer L M η δ u) := by
  apply continuous_matrix
  intro s r
  apply continuous_iff_continuousAt.mpr
  intro θ
  exact (fcTransfer_entry_analyticAt M η (δ := id) (u := fun _ => u)
    (z := θ) analyticAt_id analyticAt_const s r).continuousAt

end XXZ.Step37
