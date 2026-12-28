import AnnalsGibbs.NormScalarEntry
import AnnalsGibbs.NormEdgeUniform

/-! Lemma 3.1. Sum the squares directly on End(V)/ℂI.
The recursion follows Spin.Pass.combined_sum, with the scalar part
discarded after every site. It uses no change of basis at [m+1]=0. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Finset Filter
open scoped Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm Paper117B.Periodic
set_option maxHeartbeats 850000
variable {m M n : ℕ} {η v : ℂ} {b : Bool} {a t x : ℝ}

theorem word_residue (X Y : Bits n) (G : EndSpace m) :
    coords m (word m η v X Y (residue G)) = coords m (word m η v X Y G) := by
  have hz := (coords_zero (1:EndSpace m)).mpr ⟨1,(one_smul _ _).symm⟩
  rw [residue,map_sub,map_smul,word_one,map_sub,map_smul,map_smul,hz,smul_zero,
    smul_zero,sub_zero]

theorem word_bound {Q : EndSpace m → ℝ} {C : ℝ}
    (h : ∀ G : EndSpace m, ∀ i j, ‖G i j‖^2 ≤ C * Q G)
    (i : Coord m) (n : ℕ) (G : EndSpace m) :
    (∑ X : Bits n, ∑ Y : Bits n, ‖coords m (word m η v X Y G) i‖^2)
      ≤ (4*C) * paths η v Q n G := by
  induction n generalizing G with
  | zero =>
    simp only [word,LinearMap.id_apply,paths, Fintype.sum_unique]
    let a := G i.val.1 i.val.2
    let b := if i.val.1=i.val.2 then G 0 0 else 0
    change ‖a-b‖^2 ≤ _
    have ha : ‖a‖^2 ≤ C*Q G := h G _ _
    have hb : ‖b‖^2 ≤ C*Q G := by
      unfold b
      split
      · exact h G 0 0
      simpa using (sq_nonneg ‖a‖).trans ha
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans ?_
    nlinarith [sq_nonneg (‖a‖-‖b‖)]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),
      Fintype.sum_prod_type,paths,Fintype.sum_prod_type,Finset.mul_sum]
    apply sum_le_sum
    intro a _
    have he (X : Bits n) :
        (∑ Y : Bits (n+1), ‖coords m (word m η v (Fin.cons a X) Y G) i‖^2) =
        ∑ b : Bool, ∑ Y : Bits n,
          ‖coords m (word m η v X Y (residue (localAction η v G a b))) i‖^2 := by
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply,word_cons,LinearMap.comp_apply,word_residue]
      rfl
    simp only [Fin.consEquiv_apply,he]
    rw [Finset.sum_comm,Finset.mul_sum]
    exact sum_le_sum fun _ _ => ih _

theorem entry_bound {Q : EndSpace m → ℝ} {C : ℝ}
    (h : ∀ G : EndSpace m, ∀ i j, ‖G i j‖^2 ≤ C * Q G)
    (p : Equiv.Perm (Fin n)) (i j : Coord m) :
    meanSq (entry m η v p i j) ≤
      (4*C) * paths η v Q n (residue (unit j)) / factor m η v ^ n := by
  let A : Physical n := Matrix.of fun X Y =>
    coords m (word m η v (words p X) (words p Y) (residue (unit j))) i
  have he : entry m η v p i j = ((scalar m η v)^n)⁻¹ • A := by
    ext X Y
    simp only [entry,Matrix.of_apply,A,action,map_smul,Pi.smul_apply,Matrix.smul_apply,
      word_residue]
  rw [he,meanSq_normalize]
  have hf : 0 ≤ factor m η v := by unfold factor;positivity
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hf n)
  refine le_trans (le_of_eq ?_) (word_bound (η:=η) (v:=v) h i n (residue (unit j)))
  exact Fintype.sum_equiv (words p) _ _ fun _ => Fintype.sum_equiv (words p) _ _ fun _ => rfl

#print axioms word_residue
#print axioms word_bound
#print axioms entry_bound
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
