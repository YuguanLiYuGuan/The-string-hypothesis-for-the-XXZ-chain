import AnnalsGibbs.TailSite

/-! On the tensor product of d spins, the matrix unit |i⟩⟨j|
is the product of the corresponding single-site matrix units.
The proof by finite subsets also works after a unital embedding,
so it applies to both orders of the interval and the exterior. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

variable {n d : ℕ}

theorem tensor_single (i j : Bits d) :
    tensor (fun p => Matrix.single (i p) (j p) 1) = Matrix.single i j 1 := by
  ext x y
  by_cases h : i = x ∧ j = y
  · rcases h with ⟨rfl,rfl⟩
    simp [tensor]
  rw [Matrix.single_apply_of_ne i j 1 x y h]
  simp only [tensor,Matrix.of_apply]
  by_cases hi : i = x
  · obtain ⟨p,hp⟩ := Function.ne_iff.mp (show j ≠ y from fun hj => h ⟨hi,hj⟩)
    exact prod_eq_zero (mem_univ p) (Matrix.single_apply_of_col_ne _ _ hp _)
  · obtain ⟨p,hp⟩ := Function.ne_iff.mp hi
    exact prod_eq_zero (mem_univ p) (Matrix.single_apply_of_row_ne hp _ _ _)

theorem commute_single_of_sites (f : Physical d →+* Physical n) {X : Physical n}
    (ha : ∀ p : Fin d, ∀ a b : Bool, Commute X (f (E d p.val a b)))
    (i j : Bits d) : Commute X (f (Matrix.single i j 1)) := by
  let U (p : Fin d) : Two := Matrix.single (i p) (j p) 1
  have h (s : Finset (Fin d)) :
      Commute X (f (tensor (fun p => if p ∈ s then U p else 1))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [notMem_empty,ite_false,tensor_one,map_one]
      exact Commute.one_right _
    | @insert a s ha' ih =>
      have he : tensor (fun p => if p ∈ insert a s then U p else 1) =
          E d a.val (i a) (j a) * tensor (fun p => if p ∈ s then U p else 1) := by
        rw [E,tensor_mul]
        congr 1
        funext p
        by_cases hp : p = a
        · subst p
          simp [ha',U]
        · have hv : p.val ≠ a.val := fun he => hp (Fin.ext he)
          simp [hp,hv]
      rw [he,map_mul]
      exact (ha a _ _).mul_right ih
  simpa only [mem_univ,ite_true,U,tensor_single] using h univ

theorem commute_unitBlock {r : Bool} {l d k : ℕ} {X : Physical (l+d+k)}
    (ha : ∀ p : ℕ, offset r l k ≤ p → p < offset r l k + d → Away X p)
    (i j : Bits d) : Commute X (unitBlock r l d k i j) := by
  apply commute_single_of_sites ((leftPart r (l+d) k).comp (rightPart r l d)) _ i j
  intro p a b
  rw [RingHom.comp_apply, right_E r l p.isLt,
    left_E r k (show rightStart r l + p.val < l+d by unfold rightStart; split <;> omega)]
  apply ha
  all_goals cases r <;> simp [offset,leftStart,rightStart]

#print axioms tensor_single
#print axioms commute_single_of_sites
#print axioms commute_unitBlock
end XXZ.AnnalsGibbs.Gibbs.Bond
end
