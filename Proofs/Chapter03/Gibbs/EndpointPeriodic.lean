import AnnalsGibbs.EndpointCompact

/-! The normalized periodic error is the trace of the pass on the scalar
quotient. Apply Product.weighted_sum to the diagonal entries and take a
square root using Real.sqrt_sq and Real.sq_sqrt from mathlib4 v4.36.0,
Analysis/Real/Sqrt (Apache 2.0).
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Real
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm Paper117B.Periodic
set_option maxHeartbeats 850000

variable {m n : ℕ} {η v : ℂ} {S : State} {B : ℝ}

theorem freeNorm_sum {I : Type} [Fintype I] (A : I → Physical n)
    (hB : 0 ≤ B) (h : ∀ i, freeNorm S (A i) ≤ B) :
    freeNorm S (∑ i, A i) ≤ Fintype.card I * B := by
  have hs (i : I) : weighted (S n) (A i) ≤ B^2 := by
    rw [← Real.sq_sqrt (weighted_nonneg _ _)]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (h i) 2
  refine (Real.sqrt_le_sqrt (weighted_sum (S n) A hs)).trans_eq ?_
  rw [← mul_pow,Real.sqrt_sq (by positivity)]

theorem freeNorm_periodic_error (hp : Interior m η) (hB : 0 ≤ B)
    (h : ∀ i, freeNorm S (entry m η v (1 : Equiv.Perm (Fin n)) i i) ≤ B) :
    freeNorm S (((Spin.scalar m η v)^n)⁻¹ • error n m η v) ≤
      Fintype.card (Coord m) * B := by
  rw [periodic_error hp]
  exact freeNorm_sum _ hB h

variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [CompactSpace Z]
  {M : ℕ} {b : Bool} {a x y : X → ℝ} {ρ : Z → State} {C : ℝ}

/-- Taking the trace changes the prefactor by the dimension of the
quotient. The rate is unchanged. The norm is taken in the given
free-end state, including when the observable is a periodic product. -/
theorem compact_periodic_error (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, Admissible (M+1) b (a z) (y z)) (hne : ∀ z, x z ≠ 0)
    (hρ : Inversion.Reorder.Free ρ C) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ z t (n : ℕ),
      let η := anisotropy (a z)
      let v := point (M+1) b (a z) (x z) (y z)
      freeNorm (ρ t) (((Spin.scalar (M+1) η v)^n)⁻¹ • error n (M+1) η v) ≤
        B * exp (-γ*n) := by
  obtain ⟨B,γ,hB,hγ,hd⟩ := compact_free_decay ha hx hy h hne hρ
  have hD : 0 < Fintype.card (Coord (M+1)) := Fintype.card_pos_iff.mpr ⟨offDiagonal M⟩
  refine ⟨Fintype.card (Coord (M+1)) * B,γ,by positivity,hγ,?_⟩
  intro z t n
  dsimp only
  rw [mul_assoc]
  refine freeNorm_periodic_error (Recovery.interior_nonzero (h z).positive) (by positivity) ?_
  intro i
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hd z t n false i i)

#print axioms freeNorm_sum
#print axioms freeNorm_periodic_error
#print axioms compact_periodic_error
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
