import ProofTraceCuts
import Bridge.PairSimple
import Mathlib.Data.List.Rotate

/-! At b=0 a simultaneous permutation of the physical sites preserves the
Gibbs trace, the weighted Hilbert–Schmidt norm, and its adjoint version. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
open AnnalsGibbs Finset Matrix Gibbs Gibbs.Bond Gibbs.Centered Product
open StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Distinct.ColumnTrace.Charge.Grid
open scoped Matrix.Norms.L2Operator
set_option linter.ambiguousOpen false
set_option maxHeartbeats 900000
variable {L : ℕ}

def permute (p : Equiv.Perm (Fin L)) (X : Physical L) : Physical L :=
  Matrix.of fun x y => X (words p x) (words p y)

theorem permute_mul (p : Equiv.Perm (Fin L)) (A B : Physical L) :
    permute p (A * B) = permute p A * permute p B := by
  ext x y
  simp only [permute, Matrix.of_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (words p) fun i => A (words p x) i * B i (words p y)).symm

theorem permute_adjoint (p : Equiv.Perm (Fin L)) (A : Physical L) :
    permute p Aᴴ = (permute p A)ᴴ := rfl

theorem permute_mean (z Δ : ℝ) (p : Equiv.Perm (Fin L)) (A : Physical L) :
    mean (freeExponent 0 z Δ L) (permute p A) = mean (freeExponent 0 z Δ L) A := by
  rw [← PairCol.trace_mean, ← PairCol.trace_mean]
  congr 1
  simp only [Highest.tilt, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    permute, Matrix.of_apply]
  have e (x : Bits L) : ordinaryWeights L (spinWeight z) (words p x) =
      ordinaryWeights L (spinWeight z) x :=
    Equiv.prod_comp p (fun j => spinWeight z (x j))
  simpa only [e] using Equiv.sum_comp (words p) (fun x => ordinaryWeights L (spinWeight z) x * A x x)

theorem permute_freeNorm (z Δ : ℝ) (p : Equiv.Perm (Fin L)) (A : Physical L) :
    freeNorm (rootAt 0 z Δ) (permute p A) = freeNorm (rootAt 0 z Δ) A := by
  apply congrArg Real.sqrt
  rw [Product.weighted_trace, Product.weighted_trace, rootAt,
    root_eq _ (free_self 0 z Δ L), ← permute_adjoint, ← permute_mul]
  exact congrArg Complex.re (permute_mean z Δ p (Aᴴ * A))

theorem permute_both {z Δ c : ℝ} (p : Equiv.Perm (Fin L)) (A : Physical L) :
    Opp.Both (rootAt 0 z Δ) (permute p A) c ↔ Opp.Both (rootAt 0 z Δ) A c := by
  constructor
  · intro h
    exact ⟨(permute_freeNorm z Δ p A) ▸ h.fwd,
      by simpa only [← permute_adjoint,permute_freeNorm] using h.adj⟩
  · intro h
    exact ⟨by rw [permute_freeNorm]; exact h.fwd, by
      rw [← permute_adjoint,permute_freeNorm]
      exact h.adj⟩

#print axioms permute_mean
#print axioms permute_both
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
end
