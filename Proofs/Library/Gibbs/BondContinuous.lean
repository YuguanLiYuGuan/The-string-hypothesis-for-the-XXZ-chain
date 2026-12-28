import AnnalsGibbs.BondEnds

/-! Joint continuity at every fixed length, and a common size bound
on any compact family of couplings. No spectral assumption enters. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

variable {Z : Type} [TopologicalSpace Z] {b z Δ gL gR φ : Z → ℝ}

theorem pair_continuous (hb : Continuous b) (hΔ : Continuous Δ)
    (hφ : Continuous φ) (n i j : ℕ) :
    Continuous fun t => pair (b t) (Δ t) (φ t) n i j := by
  unfold pair phase
  fun_prop

theorem field_continuous (hz : Continuous z) (n i : ℕ) :
    Continuous fun t => field (z t) n i := hz.neg.smul continuous_const

theorem cut_continuous (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (n c : ℕ) : Continuous fun t => cutExponent (b t) (z t) (Δ t) n c := by
  apply continuous_finsetSum
  intro i _
  unfold masked
  apply (field_continuous hz _ _).add
  by_cases hi : i+1 < n ∧ i+1 ≠ c
  · simp only [ite_eq_left hi]
    exact pair_continuous hb hΔ continuous_const _ _ _
  · simp only [hi,ite_false]
    exact continuous_const

theorem free_continuous (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (n : ℕ) : Continuous fun t => freeExponent (b t) (z t) (Δ t) n :=
  cut_continuous hb hz hΔ n 0

theorem exponent_continuous (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (hl : Continuous gL) (hr : Continuous gR) (hφ : Continuous φ)
    (periodic : Bool) (n : ℕ) :
    Continuous fun t => exponent (b t) (z t) (Δ t) (gL t) (gR t) (φ t) periodic n := by
  unfold exponent
  apply (free_continuous hb hz hΔ n).add
  unfold boundary
  by_cases hn : 2 ≤ n
  · cases periodic
    · simp only [hn,ite_true,Bool.false_eq_true,ite_false]
      exact (field_continuous ((continuous_const.mul hb).mul hl) _ _).add
        (field_continuous ((continuous_const.mul hb).mul hr) _ _)
    · simp only [hn,ite_true]
      exact pair_continuous hb hΔ hφ _ _ _
  · simp only [hn,ite_false]
    exact continuous_const

variable [CompactSpace Z]

theorem compact_bound (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (hl : Continuous gL) (hr : Continuous gR) :
    ∃ C : ℝ, ∀ t, bound (b t) (z t) (Δ t) (gL t) (gR t) ≤ C := by
  have h : Continuous fun t => bound (b t) (z t) (Δ t) (gL t) (gR t) := by
    unfold bound size pairBound
    fun_prop
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨C,fun t => (Real.le_norm_self _).trans (hC t (Set.mem_univ t))⟩

theorem compact_size (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    ∃ C : ℝ, ∀ t, 16 * size (b t) (z t) (Δ t) ≤ C := by
  obtain ⟨C,hC⟩ := compact_bound hb hz hΔ (continuous_const (y:=(0:ℝ)))
    (continuous_const (y:=(0:ℝ)))
  exact ⟨C,fun t => (le_bound _ _ _ _ _).trans (hC t)⟩

#print axioms cut_continuous
#print axioms free_continuous
#print axioms exponent_continuous
#print axioms compact_bound
#print axioms compact_size
end XXZ.AnnalsGibbs.Gibbs.Bond
end
