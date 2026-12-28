import StringsIX.LinEntries

/-! Transport the rational estimates using the limiting weights. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Finset Matrix Complex
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {M n : ℕ} {v : ℂ}

private theorem map_recover (A : EndSpace (M+1)) :
    mapZ (M+1) 0 A =
      ∑ i : ScalarQuotient.Coord (M+1), ScalarQuotient.coords _ A i •
        mapZ (M+1) 0 (ScalarQuotient.unit i) := by
  have h := mapZ_one (M+1)
  have m := congrArg (mapZ (M+1) 0) (ScalarQuotient.lift_coords A)
  rw [map_sub, map_smul, h, smul_zero, sub_zero, ScalarQuotient.lift, map_sum] at m
  simpa only [map_smul] using m.symm

def quotientLift (hp : RegularZ (M+1) 0) : After (M+1) → EndSpace (M+1) :=
  Function.surjInv (mapZ_surjective hp)
theorem quotientLift_right (hp : RegularZ (M+1) 0) (u : After (M+1)) :
    mapZ (M+1) 0 (quotientLift hp u) = u := Function.surjInv_eq (mapZ_surjective hp) u

def qCoeff (hp : RegularZ (M+1) 0) (k l : Index M) (u : QIdx M) : ℂ :=
  ScalarQuotient.coords _ (quotientLift hp (Pi.single l 1)) u.2 *
    mapZ (M+1) 0 (ScalarQuotient.unit u.1) k

theorem entry_transport (hp : RegularZ (M+1) 0) (hs : v.re ≠ 0)
    (p : Equiv.Perm (Fin n)) (k l : Index M) :
    pairZ M (M+2) (M+1) 0 v p k l =
      ∑ u : QIdx M, qCoeff hp k l u • entry (M+1) I v p u.1 u.2 := by
  ext x y
  let G := quotientLift hp (Pi.single l 1)
  have e := on_quotient hs p x y G
  rw [show mapZ _ 0 G = Pi.single l 1 from quotientLift_right hp _,
      Matrix.mulVec_single_one, map_recover, ←entry_action _ _ _ p x y] at e
  change pairZ M (M+2) (M+1) 0 v p k l x y = _
  refine (congrFun e k).trans ?_
  simp only [QIdx, Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply,
    qCoeff, G, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def trBound (hp : RegularZ (M+1) 0) : ℝ :=
  ∑ k : Index M, ∑ l : Index M, ∑ u : QIdx M, ‖qCoeff hp k l u‖

theorem trBound_le (hp : RegularZ (M+1) 0) (k l : Index M) (u : QIdx M) :
    ‖qCoeff hp k l u‖ ≤ trBound hp := by
  apply le_trans _ (single_le_sum (f:=fun a => ∑ b, ∑ i, ‖qCoeff hp a b i‖)
    (fun _ _ => by positivity) (mem_univ k))
  apply le_trans _ (single_le_sum (f:=fun b => ∑ i, ‖qCoeff hp k b i‖)
    (fun _ _ => by positivity) (mem_univ l))
  exact single_le_sum (f:=fun i => ‖qCoeff hp k l i‖) (fun _ _ => norm_nonneg _) (mem_univ u)

theorem trBound_nn (hp : RegularZ (M+1) 0) : 0 ≤ trBound hp := by unfold trBound; positivity

def trCost (hp : RegularZ (M+1) 0) : ℝ :=
  (Fintype.card (QIdx M) : ℝ) * trBound hp + 1

theorem trCost_pos (hp : RegularZ (M+1) 0) : 0 < trCost hp := by
  have := trBound_nn hp
  unfold trCost
  positivity

theorem transport_free (hp : RegularZ (M+1) 0) (hs : v.re ≠ 0)
    (p : Equiv.Perm (Fin n)) (ρ : State) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i j, freeNorm ρ (entry (M+1) I v p i j) ≤ B)
    (k l : Index M) : freeNorm ρ (pairZ M (M+2) (M+1) 0 v p k l) ≤ trCost hp * B := by
  rw [entry_transport hp hs]
  refine le_trans (ScalarQuotient.freeNorm_sum _ (mul_nonneg (trBound_nn hp) hB) ?_) ?_
  · intro i
    rw [free_smul]
    exact mul_le_mul (trBound_le hp k l i) (hb _ _) (Real.sqrt_nonneg _) (trBound_nn hp)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

theorem transport_norm (hp : RegularZ (M+1) 0) (hs : v.re ≠ 0)
    (p : Equiv.Perm (Fin n)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i j, ‖entry (M+1) I v p i j‖ ≤ B)
    (k l : Index M) : ‖pairZ M (M+2) (M+1) 0 v p k l‖ ≤ trCost hp * B := by
  rw [entry_transport hp hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => trBound hp * B) ?_).trans ?_)
  · intro i _
    rw [norm_smul]
    exact mul_le_mul (trBound_le hp k l i) (hb _ _) (norm_nonneg _) (trBound_nn hp)
  · rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

#print axioms entry_transport
#print axioms transport_norm
#print axioms transport_free
end XXZ.AnnalsGibbs.Product.Rational
end
