import XXZ.PhaseThreeFibre
import XXZ.PhaseThreeResidueLift
import XXZ.PhaseThreeResidueSpan
import XXZ.FcMapDegree
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Finite freeness for a weighted polynomial system with isolated top
zero. After lifting generators, equality of generic ranks suffices by
the Orzech property. Apply it to the actual free-end Wronskian map. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step37.WeightedMap
variable {σ : Type} [Fintype σ]
local notation "A" => MvPolynomial σ ℂ

attribute [local instance] FractionRing.liftAlgebra

theorem finite_free (w v : σ → ℕ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (f : σ → A) (hd : ∀ i k, v i < k → weightedHomogeneousComponent w k (f i) = 0)
    (h0 : ∀ x : σ → ℂ, (∀ i, eval x (weightedHomogeneousComponent w (v i) (f i)) = 0) →
      x = 0) :
    Module.Finite (ring f) (A) ∧ Module.Free (ring f) (A) := by
  classical
  let q i := weightedHomogeneousComponent w (v i) (f i)
  have hq (i) : IsWeightedHomogeneous w (q i) (v i) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have hb (i k) (h : v i < k) : weightedHomogeneousComponent w k (q i) = 0 :=
    (hq i).weightedHomogeneousComponent_ne k h.ne'
  have eq (i) : q i = (∑ j ∈ Finset.range (v i),
      weightedHomogeneousComponent w j (q i)) + q i := by
    have he := sumThrough w (q i) (v i) (hb i)
    rw [Finset.sum_range_succ,(hq i).weightedHomogeneousComponent_same] at he
    exact he.symm
  have ef (i) : f i = (∑ j ∈ Finset.range (v i),
      weightedHomogeneousComponent w j (f i)) + q i := by
    have he := sumThrough w (f i) (v i) (hd i)
    rw [Finset.sum_range_succ] at he
    exact he.symm
  have hq0 : ∀ x : σ → ℂ, (∀ i, eval x
      (weightedHomogeneousComponent w (v i) (q i)) = 0) → x = 0 := by
    intro x hx
    exact h0 x fun i => by
      simpa only [(hq i).weightedHomogeneousComponent_same] using hx i
  have hfin : Module.Finite (ring f) (A) := finite w (fun i => (hw i).ne') v hv f hd h0
  have hfinq : Module.Finite (ring q) (A) := finite w (fun i => (hw i).ne') v hv q hb hq0
  have hr : genericRank (ring q) (A) = genericRank (ring f) (A) :=
    Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (fun i _ => hw i))
      ((rank_mul_weight w v hw hv q hb hq0).trans (rank_mul_weight w v hw hv f hd h0).symm)
  rw [genericRank,genericRank,
    IsFractionRing.finrank_eq (ring q) (FractionRing (ring q)) (A) (FractionRing (A)),
    IsFractionRing.finrank_eq (ring f) (FractionRing (ring f)) (A) (FractionRing (A))] at hr
  obtain ⟨ι,hι,b,hb',hli,hsp⟩ := residue_basis q w hw h0
  letI : Fintype ι := hι
  have h₁ := combine_independent q h0 b hli (residue_span q q w v hv hq eq b hb' hsp)
  have h₂ := residue_span q f w v hv hq ef b hb' hsp
  have h₃ := linearIndependent_of_top_le_span_of_card_le_finrank h₂
    (h₁.fintype_card_le_finrank.trans hr.le)
  exact ⟨hfin,Module.Free.of_basis (Module.Basis.mk h₃ h₂)⟩

end XXZ.Step37.WeightedMap

namespace XXZ.Step37.FcWronskian
theorem free_coordinate_ring (n : ℕ) {η : ℝ} (hη : 0 < η) :
    Module.Free (outputRing n (Complex.cosh η)) (MvPolynomial (Index n) ℂ) := by
  refine (WeightedMap.finite_free inputWeight outputWeight inputWeight_pos outputWeight_pos
    (coordinate (n := n) (Complex.cosh η)) ?_ ?_).2
  · intro i k hk
    apply MvPolynomial.funext
    intro x
    rw [component_eval, map_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((scaledCoeff_degree _ _ _).1.trans_lt hk)
  · exact fun x hx => scaledCoeff_fiber hη x (fun i => (component_eval _ _ _ _).symm.trans (hx i))

end XXZ.Step37.FcWronskian
