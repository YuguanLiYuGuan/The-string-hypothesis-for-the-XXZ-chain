import StringsIX.FlipIXTwist

/-! The two transformations in §1 on the physical Hamiltonian, the reduced
Hamiltonian and the Gibbs exponent. Neither transformation assumes an even length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {n m i j : ℕ}

variable (J h hL hR b z Δ gL gR φ : ℝ) (periodic : Bool)

theorem reversal_end (n : ℕ) :
    reversal n (endEnergy J hL hR Δ φ periodic n) =
      endEnergy J (-hL) (-hR) Δ (-φ) periodic n := by
  unfold endEnergy
  split
  · split
    · rw [map_smul,reversal_interaction]
    · simp only [map_add,map_neg,map_smul,reversal_Sz,neg_neg,neg_smul,smul_neg]
  · rw [map_zero]

theorem alternating_end (n : ℕ) :
    alternating n (endEnergy J hL hR Δ φ periodic n) =
      endEnergy (-J) hL hR (-Δ) (φ + Real.pi * n) periodic n := by
  unfold endEnergy
  split
  next hn =>
    split
    · rw [map_smul,alternating_seam hn,neg_smul,smul_neg]
    · rw [map_add,map_smul,map_smul,alternating_Sz (by omega),alternating_Sz (by omega)]
  · rw [map_zero]

theorem reversal_H (n : ℕ) :
    reversal n (hamiltonian J h hL hR Δ φ periodic n) =
      hamiltonian J (-h) (-hL) (-hR) Δ (-φ) periodic n := by
  simp only [hamiltonian,map_add,map_smul,map_sum,reversal_interaction,neg_zero,
    reversal_end,reversal_centered,neg_smul,smul_neg]

theorem alternating_H (n : ℕ) :
    alternating n (hamiltonian J h hL hR Δ φ periodic n) =
      hamiltonian (-J) h hL hR (-Δ) (φ + Real.pi * n) periodic n := by
  have hs : ∑ i ∈ range (n-1), alternating n (interactionEnergy Δ 0 n i (i+1)) =
      -(∑ i ∈ range (n-1), interactionEnergy (-Δ) 0 n i (i+1)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => alternating_bulk ?_ _
    have := mem_range.mp hi
    omega
  simp only [hamiltonian,map_add,map_smul,map_sum,hs,alternating_end,
    alternating_centered,smul_neg,neg_smul]

theorem reversal_dimensionless (n : ℕ) :
    reversal n (dimensionless J h hL hR Δ φ periodic n) =
      dimensionless J (-h) (-hL) (-hR) Δ (-φ) periodic n := by
  simp only [dimensionless,map_smul,map_sub,reversal_H,reversal_centered,smul_neg,neg_smul]

theorem alternating_dimensionless (n : ℕ) :
    alternating n (dimensionless J h hL hR Δ φ periodic n) =
      -dimensionless (-J) h hL hR (-Δ) (φ + Real.pi * n) periodic n := by
  rw [dimensionless,dimensionless,map_smul,map_sub,alternating_H,map_smul,
    alternating_centered,div_neg,neg_smul,neg_neg]

theorem reversal_reduced (n : ℕ) :
    reversal n (reduced Δ gL gR φ periodic n) =
      reduced Δ (-gL) (-gR) (-φ) periodic n := by
  rw [reduced,reversal_dimensionless,neg_zero]
  rfl

theorem alternating_reduced (n : ℕ) :
    alternating n (reduced Δ gL gR φ periodic n) =
      -reduced (-Δ) (-gL) (-gR) (φ + Real.pi * n) periodic n := by
  rw [reduced,alternating_dimensionless,
    reduced_eq _ _ _ _ _ _ _ (neg_ne_zero.mpr one_ne_zero),div_neg,div_neg,div_one,div_one]

theorem exponent_reduced (n : ℕ) :
    exponent b z Δ gL gR φ periodic n =
      (-b) • reduced Δ gL gR φ periodic n + z • centeredNumber n := by
  simpa only [div_one,reduced] using exponent_eq 1 0 gL gR b z Δ φ periodic one_ne_zero n

theorem reversal_exponent (n : ℕ) :
    reversal n (exponent b z Δ gL gR φ periodic n) =
      exponent b (-z) Δ (-gL) (-gR) (-φ) periodic n := by
  rw [exponent_reduced,exponent_reduced,map_add,map_smul,map_smul,
    reversal_reduced,reversal_centered,smul_neg,neg_smul z]

theorem alternating_exponent (n : ℕ) :
    alternating n (exponent b z Δ gL gR φ periodic n) =
      exponent (-b) z (-Δ) (-gL) (-gR) (φ + Real.pi * n) periodic n := by
  rw [exponent_reduced,exponent_reduced,map_add,map_smul,map_smul,
    alternating_reduced,alternating_centered,smul_neg,neg_smul,neg_neg,neg_neg]

theorem alternating_free (n : ℕ) :
    alternating n (freeExponent b z Δ n) = freeExponent (-b) z (-Δ) n := by
  simpa only [neg_zero,free_ends] using alternating_exponent b z Δ 0 0 0 false n

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_end
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_end
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_H
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_H
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_dimensionless
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_dimensionless
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_reduced
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_reduced
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.exponent_reduced
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_exponent
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_exponent
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_free
end XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
end
