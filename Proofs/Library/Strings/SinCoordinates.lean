import AnnalsGibbs.DVIIIResult
import AnnalsGibbs.ReorderPairControl
import AnnalsGibbs.EndpointPeriodic

/-! Transport from the quotient by the scalar matrices to the adjacent
spins M,M+2. Both changes of coordinates are fixed at a given η, independent of
length, physical ordering, spectral parameter and state. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Finset Matrix
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {M n : ℕ} {η v : ℂ}

private theorem recover (hp : Regular (M+1) η) (A : EndSpace (M+1)) :
    quotientMap (M+1) η A =
      ∑ i : ScalarQuotient.Coord (M+1), ScalarQuotient.coords _ A i •
        quotientMap (M+1) η (ScalarQuotient.unit i) := by
  have h : quotientMap (M+1) η 1 = 0 :=
    (quotientMap_kernel hp _).mpr ⟨1,(one_smul _ _).symm⟩
  have m := congrArg (quotientMap (M+1) η) (ScalarQuotient.lift_coords A)
  rw [map_sub, map_smul, h, smul_zero, sub_zero, ScalarQuotient.lift, map_sum] at m
  simpa only [map_smul] using m.symm

abbrev QIdx (M : ℕ) := ScalarQuotient.Coord (M+1) × ScalarQuotient.Coord (M+1)

def qCoeff (hp : Regular (M+1) η) (k l : Index M) (u : QIdx M) : ℂ :=
  ScalarQuotient.coords _ (quotientLift hp (Pi.single l 1)) u.2 *
    quotientMap (M+1) η (ScalarQuotient.unit u.1) k

theorem entry_transport (hp : Regular (M+1) η) (hs : S η v (M+1) ≠ 0)
    (p : Equiv.Perm (Fin n)) (k l : Index M) :
    entry M η v p k l =
      ∑ u : QIdx M, qCoeff hp k l u • ScalarQuotient.entry (M+1) η v p u.1 u.2 := by
  ext x y
  let G := quotientLift hp (Pi.single l 1)
  have e := entry_quotient hp hs p x y G
  rw [show quotientMap _ η G = Pi.single l 1 from quotientLift_right hp _,
      Matrix.mulVec_single_one, recover hp, ←ScalarQuotient.entry_action _ _ _ p x y] at e
  change entry M η v p k l x y = _
  refine (congrFun e k).trans ?_
  simp only [QIdx, Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply,
    qCoeff, G, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem free_smul (ρ : State) (A : Physical n) (c : ℂ) :
    freeNorm ρ (c • A) = ‖c‖ * freeNorm ρ A := by
  unfold freeNorm weighted
  rw [smul_mul_assoc, show square (c • (A * ρ n)) = ‖c‖^2 * square (A * ρ n) by
    simp only [square, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

def trBound (hp : Regular (M+1) η) : ℝ :=
  ∑ k : Index M, ∑ l : Index M, ∑ u : QIdx M, ‖qCoeff hp k l u‖

theorem trBound_le (hp : Regular (M+1) η) (k l : Index M) (u : QIdx M) :
    ‖qCoeff hp k l u‖ ≤ trBound hp := by
  apply le_trans _ (single_le_sum (f:=fun a => ∑ b, ∑ i, ‖qCoeff hp a b i‖)
    (fun _ _ => by positivity) (mem_univ k))
  apply le_trans _ (single_le_sum (f:=fun b => ∑ i, ‖qCoeff hp k b i‖)
    (fun _ _ => by positivity) (mem_univ l))
  exact single_le_sum (f:=fun i => ‖qCoeff hp k l i‖) (fun _ _ => norm_nonneg _) (mem_univ u)

theorem trBound_nn (hp : Regular (M+1) η) : 0 ≤ trBound hp := by unfold trBound; positivity

def trCost (hp : Regular (M+1) η) : ℝ :=
  (Fintype.card (QIdx M) : ℝ) * trBound hp + 1

theorem trCost_pos (hp : Regular (M+1) η) : 0 < trCost hp := by
  have := trBound_nn hp
  unfold trCost
  positivity

theorem transport_free (hp : Regular (M+1) η) (hs : S η v (M+1) ≠ 0)
    (p : Equiv.Perm (Fin n)) (ρ : State) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i j, freeNorm ρ (ScalarQuotient.entry (M+1) η v p i j) ≤ B)
    (k l : Index M) : freeNorm ρ (entry M η v p k l) ≤ trCost hp * B := by
  rw [entry_transport hp hs]
  refine le_trans (ScalarQuotient.freeNorm_sum _ (mul_nonneg (trBound_nn hp) hB) ?_) ?_
  · intro i
    rw [free_smul]
    exact mul_le_mul (trBound_le hp k l i) (hb _ _) (Real.sqrt_nonneg _) (trBound_nn hp)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

theorem transport_norm (hp : Regular (M+1) η) (hs : S η v (M+1) ≠ 0)
    (p : Equiv.Perm (Fin n)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i j, ‖ScalarQuotient.entry (M+1) η v p i j‖ ≤ B)
    (k l : Index M) : ‖entry M η v p k l‖ ≤ trCost hp * B := by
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
end XXZ.AnnalsGibbs.Product
end
