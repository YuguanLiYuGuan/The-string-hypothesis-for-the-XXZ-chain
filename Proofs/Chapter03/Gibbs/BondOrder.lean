import AnnalsGibbs.BondContinuous

/-! Order comparison at a cut, with either open end fields or a twisted
periodic bond. Compose at the level of relative factors before taking
the matrix square and normalizing. Both inequalities are unconditional. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

open scoped MatrixOrder ComplexOrder
variable {C : ℝ}

theorem relative_twice {A B D : Physical n} (h : Relative A B C) (k : Relative B D C) :
    Relative A D (C^2) := by
  obtain ⟨F,G,hf,hg,hF,hG⟩ := h
  obtain ⟨R,S,hr,hs,hR,hS⟩ := k
  have hc := (norm_nonneg _).trans hF
  refine ⟨R*F,G*S,?_,?_,?_,?_⟩
  · rw [hf,hr,Matrix.mul_assoc]
  · rw [hs,hg,Matrix.mul_assoc]
  · rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hR hF (norm_nonneg _) hc)
  · rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hG hS (norm_nonneg _) hc)

theorem relative_single {H K : Physical n} (hc : LocalCut K H C) :
    Relative (half H) (half K) (Real.exp (uniformCost C/2)) := by
  have h := half_comparison K H hc.bound
  exact relative_boundary H K h.1 h.2

variable (b z Δ gL gR φ : ℝ) (periodic o : Bool) (N D : ℕ)

/-- The two factors account for changing the ends, then removing
the bond between the two blocks. -/
theorem xxz_relative (hc : bound b z Δ gL gR ≤ C) :
    Relative (half (exponent b z Δ gL gR φ periodic (N+D)))
      (half (splitExponent o (freeExponent b z Δ N) (freeExponent b z Δ D)))
      ((Real.exp (uniformCost C/2))^2) :=
  relative_twice (relative_single (boundary_local _ _ _ _ _ _ _ _ hc))
    (relative_single (free_cut _ _ _ _ _ _ ((le_bound _ _ _ _ _).trans hc)))

theorem split_self : IsSelfAdjoint
    (splitExponent o (freeExponent b z Δ N) (freeExponent b z Δ D)) := by
  rw [split_eq]
  exact cut_self _ _ _ _ _

theorem xxz_unnormalized (hc : bound b z Δ gL gR ≤ C) :
    let X := NormedSpace.exp (exponent b z Δ gL gR φ periodic (N+D))
    let Y := join o (NormedSpace.exp (freeExponent b z Δ N))
      (NormedSpace.exp (freeExponent b z Δ D))
    let c := ((Real.exp (uniformCost C/2))^2)^2
    X ≤ (c:ℂ) • Y ∧ Y ≤ (c:ℂ) • X := by
  obtain ⟨F,G,hf,hg,hF,hG⟩ := xxz_relative b z Δ gL gR φ periodic o N D hc
  have h := And.intro (factor_bound hf hF) (factor_bound hg hG)
  rw [half_sq (exponent_self _ _ _ _ _ _ _ _),half_sq (split_self _ _ _ _ _ _),exp_split] at h
  exact h

theorem xxz_order (hc : bound b z Δ gL gR ≤ C) :
    let X := state (exponent b z Δ gL gR φ periodic (N+D))
    let Y := join o (state (freeExponent b z Δ N)) (state (freeExponent b z Δ D))
    let c := (((Real.exp (uniformCost C/2))^2)^2)^2
    X ≤ (c:ℂ) • Y ∧ Y ≤ (c:ℂ) • X := by
  have hh := exponent_self b z Δ gL gR φ periodic (N+D)
  have hk := split_self b z Δ o N D
  have h := relative_bound (half_sq hh) (half_sq hk) (partition_pos hh) (partition_pos hk)
    (xxz_relative b z Δ gL gR φ periodic o N D hc)
  rw [exp_split,join_normalized _ _ _ (free_self b z Δ N).exp_nonneg] at h
  exact h

#print axioms xxz_relative
#print axioms xxz_unnormalized
#print axioms xxz_order
end XXZ.AnnalsGibbs.Gibbs.Bond
end
