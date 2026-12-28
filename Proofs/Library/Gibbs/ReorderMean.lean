import AnnalsGibbs.Inversion
import AnnalsGibbs.Reorder
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Proposition 3.2. Apply the operator bound to both factors for the
normalized product. For the remainder, a second moment suffices for the
right pass. Uses mathlib4 v4.36.0 (Apache 2.0), Matrix.toEuclideanCLM
and ContinuousLinearMap.adjoint_inner_left. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Finset
open scoped InnerProduct InnerProductSpace
open Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 850000

variable {I J H : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {p : I → ℝ} {v : I → H} {f : I → ℂ} {A B C : ℝ}
  {U V : J → H →L[ℂ] H} {c : J → ℂ} {P : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem weighted_operator (he : P = ∑ j, (c j • U j) * V j)
    (hc : ∀ j, ‖c j‖ ≤ C) (hu : ∀ j, ‖U j‖ ≤ A) (hw : ∀ j, ‖V j‖ ≤ B) :
    ‖P‖ ≤ Fintype.card J * ((C*A)*B) := by
  let e := (Fintype.equivFin J).symm
  rw [he, ← Equiv.sum_comp e]
  refine operator_bound (fun j => c (e j) • U (e j)) (fun j => V (e j)) ?_
  intro j
  refine ⟨?_, hw _⟩
  rw [norm_smul]
  exact mul_le_mul (hc _) (hu _) (norm_nonneg _) ((norm_nonneg _).trans (hc (e j)))

theorem weighted_expansion (he : P = ∑ j, (c j • U j) * V j)
    (hc : ∀ j, ‖c j‖ ≤ C) (hu : ∀ j, ‖U j‖ ≤ A)
    (hw : ∀ j, ∑ i, p i * ‖V j (v i)‖ ^ 2 ≤ B^2)
    (hv : ∀ i, ‖v i‖ = 1) (hf : ∀ i, P (v i) = f i • v i) :
    Expansion p v f (Fintype.card J) (C*A) B := by
  let e := (Fintype.equivFin J).symm
  refine ⟨fun j => (c (e j) • U (e j))†, fun j => V (e j), ?_, ?_⟩
  · intro i
    have hx : ⟪v i, P (v i)⟫_ℂ = f i := by
      rw [hf i, inner_smul_right, inner_self_eq_norm_sq_to_K, hv i]
      simp
    have hsum : P (v i) = ∑ j, (c (e j) • U (e j)) (V (e j) (v i)) := by
      rw [he, ← Equiv.sum_comp e]
      exact map_sum (ContinuousLinearMap.apply ℂ H (v i)) _ _
    rw [← hx, hsum, inner_sum]
    exact sum_congr rfl fun j _ => (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  · intro j
    refine Or.inl ⟨?_, hw _⟩
    rw [LinearIsometryEquiv.norm_map, norm_smul]
    exact mul_le_mul (hc _) (hu _) (norm_nonneg _) ((norm_nonneg _).trans (hc (e j)))

abbrev State (L : ℕ) := EuclideanSpace ℂ (Bits L)

def op {L : ℕ} (X : Product.Physical L) : State L →L[ℂ] State L :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) X

namespace Data
variable {M N L : ℕ} {d : Data M N}

theorem operator_sum (hd : d.Valid) (L : ℕ) :
    op (d.normalizedProduct L) =
      ∑ t, (d.weight t • op (d.left L t)) * op (d.right L t) := by
  rw [reorder hd L]
  simp only [op, map_sum, map_smul, map_mul, smul_mul_assoc]

theorem product_bound (hd : d.Valid) (hc : ∀ t, ‖d.weight t‖ ≤ C)
    (hu : ∀ i j, ‖op (d.pair (Fin.revPerm (n:=L)) i j)‖ ≤ A)
    (hw : ∀ i j, ‖op (d.pair (1 : Equiv.Perm (Fin L)) i j)‖ ≤ B) :
    ‖op (d.normalizedProduct L)‖ ≤ Fintype.card (Terms M N) * ((C*A)*B) :=
  weighted_operator (operator_sum hd L) hc (fun _ => hu _ _) (fun _ => hw _ _)

theorem expansion {x : I → State L} (hd : d.Valid) (hc : ∀ t, ‖d.weight t‖ ≤ C)
    (hu : ∀ i j, ‖op (d.pair (Fin.revPerm (n:=L)) i j)‖ ≤ A)
    (hw : ∀ i j, ∑ k, p k * ‖op (d.pair 1 i j) (x k)‖ ^ 2 ≤ B^2)
    (hx : ∀ i, ‖x i‖ = 1) (hf : ∀ i, op (d.normalizedProduct L) (x i) = f i • x i) :
    Expansion p x f (Fintype.card (Terms M N)) (C*A) B :=
  weighted_expansion (operator_sum hd L) hc (fun _ => hu _ _) (fun _ => hw _ _) hx hf

end Data
#print axioms weighted_operator
#print axioms weighted_expansion
#print axioms Data.operator_sum
#print axioms Data.product_bound
#print axioms Data.expansion
end XXZ.AnnalsGibbs.Inversion.Reorder
end
