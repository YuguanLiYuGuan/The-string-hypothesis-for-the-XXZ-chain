import XXZ.PhaseFourSiteStripRows

/-! The fused exchange matrix preserves total auxiliary weight, including
at a general spectral argument. Use Pass.pass_count on one site at a time
so that each site can have a different spectral argument. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Exchange
open Bethe Matrix Finset
variable {m n : ℕ} {η r : ℂ}

theorem pass_weight (η : ℂ) (v : Fin n → ℂ) (a : List (Fin n)) (f : Aux (Fin n)) (k : ℕ)
    (hf : ∀ j ≤ m, ∀ x, j + numberDown x ≠ k → f j x = 0) :
    ∀ j ≤ m, ∀ x, j + numberDown x ≠ k → pass m η v a f j x = 0 := by
  induction a with
  | nil => exact hf
  | cons i a ih => exact Pass.pass_count η (v i) [i] (pass m η v a f) k ih

theorem exchange_weight (η r : ℂ) (i j : Fin (m+1) × Fin (n+1))
    (h : i.1.val + i.2.val ≠ j.1.val + j.2.val) :
    matrix m n η r i j = 0 := by
  rw [matrix, LinearMap.toMatrix'_apply]
  have hx : numberDown (representative i.2) = i.2.val := congrArg Fin.val (down_rep i.2)
  refine pass_weight (m:=m) η (descending η r) (List.ofFn id).reverse
    (expandPair (Pi.single j 1)) (j.1.val + j.2.val) ?_ i.1.val (by omega)
    (representative i.2) (by rwa [hx])
  intro k hk x hne
  have he : (clip m k, down x) ≠ j := by
    intro e
    apply hne
    rw [← e]
    simp [clip,down,min_eq_left hk]
  simp [expandPair,he]

theorem vacuum_row (η r : ℂ) (j : Fin (m+1) × Fin (m+1)) :
    matrix m m η r (0,0) j =
      if j = (0,0) then matrix m m η r (0,0) (0,0) else 0 := by
  split
  · next h => rw [h]
  · next h =>
    apply exchange_weight
    intro e
    exact h (Prod.ext (Fin.ext (by dsimp at e ⊢; omega)) (Fin.ext (by dsimp at e ⊢; omega)))

theorem vacuum_col (η r : ℂ) (j : Fin (m+1) × Fin (m+1)) :
    matrix m m η r j (0,0) =
      if j = (0,0) then matrix m m η r (0,0) (0,0) else 0 := by
  split
  · next h => rw [h]
  · next h =>
    apply exchange_weight
    intro e
    exact h (Prod.ext (Fin.ext (by dsimp at e ⊢; omega)) (Fin.ext (by dsimp at e ⊢; omega)))

theorem vacuum_nonzero (hu : IsUnit (matrix m m η r)) :
    matrix m m η r (0,0) (0,0) ≠ 0 := by
  intro hz
  have he := congrArg (fun X : PairMatrix m m => X (0,0) (0,0))
    (Matrix.mul_nonsing_inv (matrix m m η r) ((Matrix.isUnit_iff_isUnit_det _).mp hu))
  have hr (j) : matrix m m η r (0,0) j = 0 := by rw [vacuum_row, hz, ite_self]
  simp [Matrix.mul_apply, hr] at he

#print axioms pass_weight
#print axioms exchange_weight
#print axioms vacuum_row
#print axioms vacuum_col
#print axioms vacuum_nonzero
end XXZ.AnnalsGibbs.Product.PassNorm
end
