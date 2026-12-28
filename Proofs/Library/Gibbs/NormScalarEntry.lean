import AnnalsGibbs.NormScalar

/-! The action on the quotient in the coordinates Gᵢⱼ - δᵢⱼ G₀₀.
Only the invariance of the scalar matrices is needed. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator Topology
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 800000

variable {M m n : ℕ} {η v : ℂ} {H : ℝ}

/-- Row i is the output coordinate, column j the input matrix unit. -/
def entry (m : ℕ) (η v : ℂ) (p : Equiv.Perm (Fin n)) (i j : Coord m) :
    Physical n := Matrix.of fun x y =>
  coords m (action m η v (words p x) (words p y) (unit j)) i

theorem entry_action (m : ℕ) (η v : ℂ) (p : Equiv.Perm (Fin n)) (x y : Bits n)
    (G : EndSpace m) :
    (Matrix.of fun i j => entry m η v p i j x y) *ᵥ coords m G =
      coords m (action m η v (words p x) (words p y) G) := by
  let F := coords m ∘ₗ (((scalar m η v)^n)⁻¹ • word m η v (words p x) (words p y))
  have h₁ : F 1 = 0 := by
    have hz := (coords_zero (1:EndSpace m)).mpr ⟨1,(one_smul _ _).symm⟩
    simp only [F, LinearMap.comp_apply, LinearMap.smul_apply, word_one, map_smul,
      hz, smul_zero]
  have he : F (lift (coords m G)) = F G := by rw [lift_coords,map_sub,map_smul,h₁,smul_zero,sub_zero]
  change _ = F G
  rw [← he, lift, map_sum]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  rfl

theorem entry_U (η v : ℂ) (p : Equiv.Perm (Fin n)) (i j : Coord (M+1)) :
    entry (M+1) η v p i j =
      U M η v p j.val.1 j.val.2 i.val.1 i.val.2 -
        if i.val.1=i.val.2 then U M η v p j.val.1 j.val.2 0 0 else 0 := by
  ext x y
  by_cases h : i.val.1 = i.val.2 <;> simp [entry,coords,unit,U,h]

theorem norm_entry (p : Equiv.Perm (Fin n))
    (hu : ∀ i j a b, ‖U M η v p i j a b‖ ≤ H) (i j : Coord (M+1)) :
    ‖entry (M+1) η v p i j‖ ≤ 2*H := by
  rw [entry_U, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hu _ _ _ _) ?_)
  split
  · exact hu _ _ _ _
  rw [norm_zero]
  exact (norm_nonneg _).trans (hu 0 0 0 0)

theorem uniform_entry
    (hu : ∀ n (p : Equiv.Perm (Fin n)) i j a b, ‖U M η v p i j a b‖ ≤ H) :
    ∀ n (p : Equiv.Perm (Fin n)) i j, ‖entry (M+1) η v p i j‖ ≤ 2*H :=
  fun n p => norm_entry p (hu n p)

theorem local_entry {T : Type} [TopologicalSpace T] {s : T} {a w : T → ℂ}
    (hu : ∀ᶠ t in 𝓝 s, ∀ n (p : Equiv.Perm (Fin n)) i j c d, ‖U M (a t) (w t) p i j c d‖ ≤ H) :
    ∀ᶠ t in 𝓝 s, ∀ n (p : Equiv.Perm (Fin n)) i j, ‖entry (M+1) (a t) (w t) p i j‖ ≤ 2*H :=
  hu.mono fun _ ht => uniform_entry ht

#print axioms entry_action
#print axioms entry_U
#print axioms norm_entry
#print axioms uniform_entry
#print axioms local_entry
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
