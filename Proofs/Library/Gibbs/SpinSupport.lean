import AnnalsGibbs.SpinMatrix

/-! The commutant of all matrix units on one side of a cut consists
of operators acting on the other side. Evaluating the commutator
against a fixed exterior spin configuration gives the entries directly. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {N n d : ℕ}

theorem exists_matrix_of_commute (e : Bits N ≃ Bits n × Bits d)
    (f : Physical d →+* Physical N)
    (hf : ∀ (U : Physical d) (x y : Bits N),
      f U x y = (1 : Physical n) (e x).1 (e y).1 * U (e x).2 (e y).2)
    {X : Physical N} (ha : ∀ i j, Commute X (f (Matrix.single i j 1))) :
    ∃ A : Physical n, ∀ x y, X x y = A (e x).1 (e y).1 * (1 : Physical d) (e x).2 (e y).2 := by
  let o : Bits d := fun _ => false
  refine ⟨Matrix.of (fun i j => X (e.symm (i,o)) (e.symm (j,o))),?_⟩
  intro x y
  let w := e.symm ((e y).1,o)
  let z := e.symm ((e x).1,o)
  let U := f (Matrix.single (e y).2 o 1)
  have hc : Commute X U := ha _ _
  have hl : (X * U) x w = X x y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · have hw : e w = ((e y).1,o) := e.apply_symm_apply _
      simp [U,hf,hw,Matrix.one_apply]
    · intro q _ hq
      by_cases h : (e q).1 = (e y).1
      · have ne : (e y).2 ≠ (e q).2 := fun h' => hq (e.injective (Prod.ext h h'.symm))
        simp [U,w,hf,ne]
      · simp [U,w,hf,h]
    · simp
  change X x y = X z w * (1 : Physical d) (e x).2 (e y).2
  rw [← hl,hc.eq,Matrix.mul_apply,Finset.sum_eq_single z]
  · simp [U,z,hf,Matrix.single_apply,Matrix.one_apply,eq_comm,mul_comm]
  · intro q _ hq
    by_cases h : (e x).1 = (e q).1
    · have ne : o ≠ (e q).2 := by
        intro he
        apply hq
        apply e.injective
        rw [show e z = ((e x).1,o) from e.apply_symm_apply _]
        exact Prod.ext h.symm he.symm
      simp [U,hf,ne]
    · simp [U,hf,h]
  · simp

theorem exists_leftPart_of_away {r : Bool} {X : Physical (n+d)}
    (ha : ∀ p : ℕ, rightStart r n ≤ p → p < rightStart r n + d → Away X p) :
    ∃ A : Physical n, X = leftPart r n d A := by
  have hc : ∀ i j, Commute X (rightPart r n d (Matrix.single i j 1)) := by
    apply commute_single_of_sites
    intro p a b
    rw [right_E r n p.isLt]
    exact ha _ (by omega) (by omega) a b
  obtain ⟨A,hA⟩ := exists_matrix_of_commute (pieces r n d) (rightPart r n d)
    (fun _ _ _ => rfl) hc
  exact ⟨A, Matrix.ext hA⟩

theorem exists_rightPart_of_away {r : Bool} {X : Physical (n+d)}
    (ha : ∀ p : ℕ, leftStart r d ≤ p → p < leftStart r d + n → Away X p) :
    ∃ A : Physical d, X = rightPart r n d A := by
  have hc : ∀ i j, Commute X (leftPart r n d (Matrix.single i j 1)) := by
    apply commute_single_of_sites
    intro p a b
    rw [left_E r d p.isLt]
    exact ha _ (by omega) (by omega) a b
  obtain ⟨A,hA⟩ := exists_matrix_of_commute ((pieces r n d).trans (Equiv.prodComm _ _))
    (leftPart r n d) (fun _ _ _ => mul_comm _ _) hc
  refine ⟨A, Matrix.ext fun x y => ?_⟩
  exact (hA x y).trans (mul_comm _ _)

#print axioms exists_matrix_of_commute
#print axioms exists_leftPart_of_away
#print axioms exists_rightPart_of_away
end XXZ.AnnalsGibbs.Gibbs.Bond
end
