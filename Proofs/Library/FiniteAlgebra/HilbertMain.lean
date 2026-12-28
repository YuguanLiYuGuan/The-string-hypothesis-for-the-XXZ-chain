import XXZ.PhaseThreeHilbert

/-! Weighted Hilbert series of the top Wronskian system at the origin.
The two products have the actual site and coefficient weights. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step37.WeightedMap.Graded

variable {σ : Type} [Fintype σ]

theorem top_hilbert (w d : σ → ℕ) (hw : ∀ i, 0 < w i) (hd : ∀ i, 0 < d i)
    (q : σ → MvPolynomial σ ℂ) (hq : ∀ i, IsWeightedHomogeneous w (q i) (d i))
    (h0 : ∀ x : σ → ℂ, (∀ i, eval x (q i) = 0) → x = 0) :
    series w (Ideal.span (Set.range q)) * (∏ i, factor (w i)) = ∏ i, factor (d i) := by
  obtain ⟨hfin,hfree⟩ := finite_free w d hw hd q
    (fun i k hk => (hq i).weightedHomogeneousComponent_ne k hk.ne')
    (fun x hx => h0 x fun i => by
      simpa only [(hq i).weightedHomogeneousComponent_same] using hx i)
  exact hilbert hw hq

end XXZ.Step37.WeightedMap.Graded

namespace XXZ.Step37.FcWronskian
open WeightedMap.Graded

def leadingCoordinates (n : ℕ) (z : ℂ) (i : Index n) :=
  weightedHomogeneousComponent inputWeight (outputWeight i) (coordinate z i)

theorem wronskian_hilbert (n : ℕ) {η : ℝ} (hη : 0 < η) :
    series inputWeight (Ideal.span (Set.range (leadingCoordinates n (Complex.cosh η)))) *
      (∏ i : Index n, factor (inputWeight i)) = ∏ i : Index n, factor (outputWeight i) := by
  refine top_hilbert inputWeight outputWeight inputWeight_pos outputWeight_pos _
    (fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _) ?_
  exact fun x hx => scaledCoeff_fiber hη x (fun i => (component_eval _ _ _ _).symm.trans (hx i))

end XXZ.Step37.FcWronskian

