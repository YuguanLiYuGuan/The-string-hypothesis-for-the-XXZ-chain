import Mathlib
import XXZ.Step34MomentMarginals
import XXZ.Step34MomentModes
import XXZ.Step34Modes

/-! To identify the free compression it suffices to construct a free
orthogonal frame and check the elementary determinant matrix elements.
No nonresonance hypothesis or moment estimate enters these inputs. -/
noncomputable section
namespace XXZ.Step34
open Step33
variable {n : ℕ}

/-- Remaining finite determinant identities. For the actual chain, the
candidate columns of V are Slater determinants of the normalized sine
modes, with the two entries of a double consecutive in the specified
order. The statement needs only the listed matrix elements. -/
def SlaterData (K : Matrix (Word n) (Word n) ℝ) : Prop :=
  ∃ p : Pairing n, ∃ V : Matrix (Word n) (Word n) ℝ,
    V.transpose * V = 1 ∧ K * V = V * Matrix.diagonal (modeEnergy p) ∧
    let A := V.transpose * Matrix.diagonal (fun w : Word n => (domainWallCount w : ℝ)) * V
    (∀ w, A w w = diagonalExpectation p w) ∧
      (∀ w v, w ≠ v → modeEnergy p w = modeEnergy p v → Modes.RawOff p w v (A w v))

theorem free_of_slater {K : Matrix (Word n) (Word n) ℝ} (hn : 1 ≤ n)
    (hs : SlaterData K) : FreeModes K := by
  obtain ⟨p,V,hv,kv,hdiag,hoff⟩ := hs
  refine ⟨p,V,hv,kv,fun i j he => ?_⟩
  by_cases h : i = j
  · subst j
    rw [hdiag,diagonal_reduction hn]
    simp [compression]
  · rw [Modes.offdiag (hoff i j h he) h he,if_neg h,add_zero]

end XXZ.Step34
