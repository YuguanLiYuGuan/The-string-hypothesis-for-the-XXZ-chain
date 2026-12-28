import StringsIX.BandIXResult
import StringsIX.SeamIXHot
import StringsIX.ImpxIXIdentities
import StringsIX.RatDifferentIrrational

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

namespace SeriesEnd
variable {α : Fin d → ℂ} {A B U V : JointOp d} {r s : ℝ}

theorem trace_zero {P : Source W b} (he : P.Z = Z W z) (hb : b = 0) :
    ∃ r : ℝ, ∀ d y, P.Z b d y = (XXZ.AnnalsGibbs.Distinct.trace r d:ℂ) := by
  rw [he,hb]
  refine ⟨z,fun d y => ?_⟩
  cases d with
  | zero => simp [Z_zero,XXZ.AnnalsGibbs.Distinct.trace]
  | succ m => exact Z_atZero W z m y

variable {T : ℕ → ℝ → ℝ}

theorem axes_real
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t))
    (hw : W.s W.η ≠ 0) (hs : Separated W 0) (h : FreeAnalytic z (W.c W.η).re) (b : ℝ) :
      ∃ P : Source W b, P.Z = Z W z ∧ ∀ T : ℕ → ℝ → ℝ,
        (∀ j, (Axis.row hs j).Equation P (T j)) → (∀ j x, 0 < T j x) →
        ∀ {i j : ℕ}, i ≠ j → ∀ {U : Set ℝ}, IsOpen U → U.Nonempty →
        ∀ k : ℝ, ¬ ∀ x ∈ U, T i x = k * T j x := by
  obtain ⟨P,he,_,hP⟩ := all_sources (hp.imp id Or.inl) hw h b
  have h₀ := trace_zero he
  exact ⟨P,he,fun _ hT ht _ _ hij _ ho hu k => Axis.different hs hP h₀ hT ht hij ho hu k⟩

theorem irrational_real {a : ℝ} (ht : Irrational (a/Real.pi))
    (ha : a/Real.pi < 1/2) (hw : (Q.hyperbolic a).s (Q.hyperbolic a).η ≠ 0)
    (h : FreeAnalytic z ((Q.hyperbolic a).c (Q.hyperbolic a).η).re) (b : ℝ) :
      ∃ P : Source (Q.hyperbolic a) b, P.Z = Z (Q.hyperbolic a) z ∧ ∀ T : ℕ → ℝ → ℝ,
        (∀ j, (Plane.row (a/Real.pi) (Plane.scale_nonzero ht) j).Equation P (T j)) →
        (∀ j x, 0 < T j x) →
        ∀ {i j : ℕ}, i ≠ j → ∀ {U : Set ℝ}, IsOpen U → U.Nonempty →
        ∀ k : ℝ, ¬ ∀ x ∈ U, T i x = k * T j x := by
  obtain ⟨P,he,_,hP⟩ := all_sources (.inr (.inr ⟨a,rfl⟩)) hw h b
  have h₀ := trace_zero he
  exact ⟨P,he,fun _ hT ht' _ _ hij _ ho hu k =>
    Plane.different ht ha hP h₀ hT ht' hij ho hu k⟩

#print axioms trace_zero
#print axioms axes_real
#print axioms irrational_real
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
