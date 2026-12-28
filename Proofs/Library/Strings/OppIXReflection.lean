import StringsIX.OppIXOpenPair
import StringsIX.CoreMirror

/-! Finite-chain reflection. The free-end exponent and its mean are
invariant at every real tilt by CoreMirror. For the weighted norm we
apply the mean identity to Aᴴ A. All reindexing is on the physical
bits. The two auxiliary indices and the complex coefficients stay fixed.

CoreMirror uses Matrix.reindexAlgEquiv and Matrix.reindexStarAlgEquiv
from Mathlib.LinearAlgebra.Matrix.Reindex (leanprover-community/mathlib4
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Apache-2.0, Lean 4.36). -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Product XXZ.StringsIX.Returns
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 390000

open Gibbs Gibbs.Bond
variable {M n : ℕ}

theorem reflect_adjoint (A : Physical n) :
    Bond.reflect n Aᴴ = (Bond.reflect n A)ᴴ := rfl

theorem reflect_complex_smul (a : ℂ) (A : Physical n) :
    Bond.reflect n (a • A) = a • Bond.reflect n A := rfl

theorem reflect_weighted (b z Δ : ℝ) (A : Physical n) :
    weighted (Gibbs.root (freeExponent b z Δ) n) (Bond.reflect n A) =
      weighted (Gibbs.root (freeExponent b z Δ) n) A := by
  rw [weighted_trace,weighted_trace,root_eq _ (free_self b z Δ n),
    ← reflect_adjoint,← map_mul]
  exact congrArg Complex.re (Bond.reflect_mean b z Δ (Aᴴ * A))

theorem reflect_freeNorm (b z Δ : ℝ) (A : Physical n) :
    freeNorm (Gibbs.root (freeExponent b z Δ)) (Bond.reflect n A) =
      freeNorm (Gibbs.root (freeExponent b z Δ)) A :=
  congrArg Real.sqrt (reflect_weighted b z Δ A)

theorem reflect_row (n : ℕ) (η u : ℂ) (i j : Fin (M+1)) :
    Bond.reflect n (row M η u (order false n) i j) =
      row M η u (order true n) i j := by
  ext x y
  change row M η u 1 i j (words (order true n) x) (words (order true n) y) = _
  rw [row_up,row_entry]

theorem reflect_pair (n : ℕ) (η u G z : ℂ) (i j : DoubleIndex M M) :
    Bond.reflect n (Opp.pair M n η u G z (order false n) i j) =
      Opp.pair M n η u G z (order true n) i j := by
  rw [Opp.pair,Opp.pair,reflect_complex_smul,map_mul,reflect_row,reflect_row]

/-- Reflection just permutes the matrix entries of the family. -/
theorem reflect_derivM (A : ℂ → Physical n) :
    Bond.reflect n (derivM A) = derivM (fun z => Bond.reflect n (A z)) := rfl

theorem reflect_error (n : ℕ) (η u G d : ℂ) (i j : DoubleIndex M M) :
    Bond.reflect n (Opp.error M n η u G d (order false n) i j) =
      Opp.error M n η u G d (order true n) i j := by
  simp only [Opp.error,map_sub,reflect_complex_smul,reflect_derivM,Opp.reflect_pair]

theorem error_reflection (M n : ℕ) (η u G d : ℂ) (i j : DoubleIndex M M) (b z Δ : ℝ) :
    let X := fun r => Opp.error M n η u G d (order r n) i j
    let S := Gibbs.root (freeExponent b z Δ)
    ‖X true‖ = ‖X false‖ ∧ freeNorm S (X true) = freeNorm S (X false) ∧
      freeNorm S (X true)ᴴ = freeNorm S (X false)ᴴ := by
  dsimp only
  rw [← reflect_error,Bond.reflect_norm,reflect_freeNorm,← reflect_adjoint,reflect_freeNorm]
  exact ⟨rfl,rfl,rfl⟩

theorem error_control (M n : ℕ) (η u G d : ℂ) (i j : DoubleIndex M M) (b z Δ : ℝ)
    {B C : ℝ} (h : Model.Control (Model.rootAt b z Δ)
      (Opp.error M n η u G d (order false n) i j) B C) :
    Model.Control (Model.rootAt b z Δ) (Opp.error M n η u G d (order true n) i j) B C := by
  obtain ⟨ho,hf,ha⟩ := error_reflection M n η u G d i j b z Δ
  exact ⟨ho.le.trans h.op,hf.le.trans h.forward,ha.le.trans h.backward⟩

#print axioms XXZ.StringsIX.Resonance.Opp.reflect_adjoint
#print axioms XXZ.StringsIX.Resonance.Opp.reflect_complex_smul
#print axioms XXZ.StringsIX.Resonance.Opp.reflect_weighted
#print axioms XXZ.StringsIX.Resonance.Opp.reflect_freeNorm
#print axioms XXZ.StringsIX.Resonance.Opp.reflect_row
#print axioms XXZ.StringsIX.Resonance.Opp.reflect_pair
#print axioms XXZ.StringsIX.Resonance.Opp.reflect_derivM
#print axioms XXZ.StringsIX.Resonance.Opp.reflect_error
#print axioms XXZ.StringsIX.Resonance.Opp.error_reflection
#print axioms XXZ.StringsIX.Resonance.Opp.error_control
end XXZ.StringsIX.Resonance.Opp
end
