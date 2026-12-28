import XXZ.PhaseThreeOddPowerCoeff

/-! Step 61 rank, §3. Interpolate the generating function on the single
nodes after cancellation of opposite pairs. The interpolation points are
zero and the reciprocals of the nodes. This avoids any assumption of
algebraic independence for finitely many power sums. -/
noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Alternant

def weight (s : Finset ℝ) (x : ℝ) : ℝ :=
  ∏ y ∈ s.erase x, ((x+y)/(x-y))

section
open Polynomial
private lemma degProd (s : Finset ℝ) (f : ℝ → ℝ[X]) (h : ∀ x, (f x).natDegree ≤ 1) :
    (∏ x ∈ s, f x).natDegree ≤ s.card := by
  apply (natDegree_prod_le _ _).trans
  simpa using (sum_le_sum (s:=s) (fun x _ => h x))

theorem interpolate (s : Finset ℝ) (h : 0 ∉ s) :
    (∏ x ∈ s, (1+C x * X)) = (∏ x ∈ s, (1-C x * X)) +
      ∑ x ∈ s, C (2*x*weight s x) * X * ∏ y ∈ s.erase x, (1-C y * X) := by
  have h0 (x : ℝ) (hx : x ∈ s) : x ≠ 0 := by rintro rfl; exact h hx
  have hex : 0 ∉ s.image Inv.inv := by simpa
  have hcard : (insert 0 (s.image Inv.inv)).card = s.card+1 := by
    rw [card_insert_of_notMem hex,card_image_of_injective _ inv_injective]
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 (s.image Inv.inv))
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [eval_prod,eval_finsetSum]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hx0 := h0 x hx
    simp only [eval_add,eval_sub,eval_prod,eval_mul,eval_C,eval_X,eval_one,eval_finsetSum]
    have hz : ∏ y ∈ s, (1-y*x⁻¹) = 0 := prod_eq_zero hx (by simp [hx0])
    rw [hz,zero_add,sum_eq_single_of_mem x hx]
    · rw [← mul_prod_erase s (fun y : ℝ => 1+y*x⁻¹) hx]
      have hi : ∏ y ∈ s.erase x, (1+y*x⁻¹) =
          weight s x * ∏ y ∈ s.erase x, (1-y*x⁻¹) := by
        unfold weight
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun y hy => ?_
        have hxy := sub_ne_zero.mpr (mem_erase.mp hy).1.symm
        field_simp
      rw [hi]
      field_simp
      ring
    · intro y _ hxy
      have hz' : ∏ a ∈ s.erase y, (1-a*x⁻¹) = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨Ne.symm hxy,hx⟩) (by simp [hx0])
      rw [hz',mul_zero]
  · have hm (s : Finset ℝ) : (∏ x ∈ s, (1-C x * X)).natDegree ≤ s.card :=
      degProd _ _ (fun x => natDegree_sub_le _ _ |>.trans
        (max_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X.le)))
    rw [hcard,Nat.lt_succ_iff]
    refine max_le (degProd _ _ (fun x => natDegree_add_le _ _ |>.trans
      (max_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X.le)))) ?_
    apply (natDegree_add_le _ _).trans
    refine max_le (hm s) (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    refine (natDegree_mul_le ..).trans ((Nat.add_le_add
      ((natDegree_C_mul_le ..).trans natDegree_X.le) (hm _)).trans ?_)
    rw [card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
end
end XXZ.Step61.Fixed.Alternant

