import XXZ.FcBoxEmbed
import XXZ.FcBoxUpper
import XXZ.FcFilteredBound
import XXZ.FcBoxCountRank
import XXZ.FcGeneric

/-! Degree of the free-end Wronskian map by comparison of two weighted filtrations. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step37.FcWronskian

theorem generic_rank (n : ℕ) {η : ℝ} (hη : 0 < η) :
    WeightedMap.genericRank (outputRing n (Complex.cosh η)) (MvPolynomial (Index n) ℂ) =
      (2*n).choose n := by
  let f := coordinate (n := n) (Complex.cosh η)
  have hfin := finite_coordinate_ring n hη
  have hi := coordinates_independent n hη
  have hb : ∀ i k, outputWeight i < k →
      weightedHomogeneousComponent inputWeight k (f i) = 0 := by
    intro i k hk
    apply MvPolynomial.funext
    intro x
    rw [component_eval, map_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((scaledCoeff_degree _ _ _).1.trans_lt hk)
  have hv : ∀ x : Index n → ℂ, (∀ i,
      eval x (weightedHomogeneousComponent inputWeight (outputWeight i) (f i)) = 0) → x = 0 :=
    fun x hx => scaledCoeff_fiber hη x (fun i => (component_eval _ _ _ _).symm.trans (hx i))
  obtain ⟨G,hG⟩ := WeightedMap.embed_free (outputRing n (Complex.cosh η)) (MvPolynomial (Index n) ℂ)
  obtain ⟨H,hH⟩ := WeightedMap.embed_finite (outputRing n (Complex.cosh η)) (MvPolynomial (Index n) ℂ)
  obtain ⟨c,hc⟩ := WeightedMap.upper_comparison inputWeight outputWeight
    inputWeight_pos outputWeight_pos f hb hi G hG
  obtain ⟨d,hd⟩ := WeightedMap.lower_comparison inputWeight outputWeight
    inputWeight_pos outputWeight_pos f hb hv hi H hH
  exact le_antisymm (box_rank_le n _ c hc) (box_le_rank n _ d hd)

/-- A single exceptional hypersurface suffices, even if the input polynomials
must also avoid a prescribed proper hypersurface. -/
theorem regular_solutions (n : ℕ) {η : ℝ} (hη : 0 < η)
    {p : MvPolynomial (Index n) ℂ} (hp : p ≠ 0) :
    ∃ b : MvPolynomial (Index n) ℂ, b ≠ 0 ∧ ∀ y : Index n → ℂ, eval y b ≠ 0 →
      (∃ w : Fin ((2*n).choose n) → Index n → ℂ, Function.Injective w ∧
        ∀ a, mapCoeff n (Complex.cosh η) (w a) = y) ∧
      ∀ x, mapCoeff n (Complex.cosh η) x = y → eval x p ≠ 0 := by
  have hfin := finite_coordinate_ring n hη
  obtain ⟨b,hb,h⟩ := WeightedMap.generic (coordinate (n := n) (Complex.cosh η))
  obtain ⟨c,hc,j⟩ := WeightedMap.avoid (coordinate (n := n) (Complex.cosh η)) hp
  change ∀ y : Index n → ℂ, eval y b ≠ 0 →
    ∃ w : Fin (WeightedMap.genericRank (outputRing n (Complex.cosh η))
      (MvPolynomial (Index n) ℂ)) → Index n → ℂ, _ at h
  rw [generic_rank n hη] at h
  refine ⟨b*c, mul_ne_zero hb hc, fun y hy => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hy
  obtain ⟨w, hw, he⟩ := h y hy.1
  exact ⟨⟨w,hw,fun a => funext fun i => (coordinate_eval _ _ _).symm.trans (he a i)⟩,
    fun x hx => j y x hy.2 (fun i => (coordinate_eval _ _ _).trans (congrFun hx i))⟩

end XXZ.Step37.FcWronskian
