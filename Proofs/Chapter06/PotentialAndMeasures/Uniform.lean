import AFYBoundary
import AFYMatrix

/-! Normalization of a fixed finite list of edge weights in an end coordinate.
A power y^m removes the boundary poles simultaneously. Only the chain-length
threshold depends on the compact test set in the punctured disc. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Filter Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem uniform_edges {ι : Type*} [Fintype ι] {b s : ι → ℂ → ℂ}
    (hb : ∀ j, MeromorphicAt (b j) 0) (hs : ∀ j, AnalyticAt ℂ (s j) 0) :
    ∃ (m : ℕ) (C R : ℝ), 0 < C ∧ 0 < R ∧
      (∀ j, ∀ n : ℕ, 0 < n → DiscBound n C R (fun y => y^m * b j y * s j y^n)) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ closedBall (0:ℂ) R → (0:ℂ) ∉ K →
        ∀ᶠ n : ℕ in atTop, ∀ j, s j 0 ≠ 0 → (¬ ∀ᶠ y in 𝓝[≠] (0:ℂ), b j y = 0) →
          ∀ y ∈ K, Real.exp (-(C*n)) ≤ ‖y^m * b j y * s j y^n‖ := by
  obtain ⟨m,hm⟩ := common_poles hb
  let f : ι ⊕ ι → ℂ → ℂ := Sum.elim (fun j y => y^m * b j y) s
  have hf : ∀ j, AnalyticAt ℂ (f j) 0 := by
    rintro (j|j)
    · exact hm j
    · exact hs j
  obtain ⟨c,R,hc,hR,H⟩ := common_disc hf
  refine ⟨m,2*c+1,R,by positivity,hR,?_,?_⟩
  · intro j n hn
    refine ⟨fun y hy => (H (.inl j) y hy).1.mul ((H (.inr j) y hy).1.pow n),?_⟩
    intro y hy
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [norm_mul,norm_pow]
    calc
      _ ≤ Real.exp c * (Real.exp c)^n :=
        mul_le_mul (H (.inl j) y hy).2.1
          (pow_le_pow_left₀ (norm_nonneg _) (H (.inr j) y hy).2.1 n)
          (by positivity) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]; nlinarith
  intro K hk hsub hzero
  apply eventually_all.mpr
  intro j
  by_cases h : s j 0 ≠ 0 ∧ ¬ ∀ᶠ y in 𝓝[≠] (0:ℂ), b j y = 0
  · by_cases hne : K.Nonempty
    · have hcK : ContinuousOn (fun y => ‖y^m * b j y‖) K :=
        fun y hy => (H (.inl j) y (hsub hy)).1.continuousAt.norm.continuousWithinAt
      obtain ⟨a,ha,hmin⟩ := hk.exists_isMinOn hne hcK
      have hn : ¬ ∀ᶠ y in 𝓝[≠] (0:ℂ), f (.inl j) y = 0 := by
        intro he
        apply h.2
        filter_upwards [he,self_mem_nhdsWithin] with y hy hy'
        exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero m hy')
      have hp : 0 < ‖a^m * b j a‖ := norm_pos_iff.mpr
        ((H (.inl j) a (hsub ha)).2.2.2 hn (fun he => hzero (he ▸ ha)))
      filter_upwards [edge_lower hp c] with n hn'
      intro _ _ y hy
      refine le_trans ?_ (hn' _ _ (hmin hy) ((H (.inr j) y (hsub hy)).2.2.1 h.1))
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact Eventually.of_forall fun _ _ _ y hy => (hne ⟨y,hy⟩).elim
  · exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim

#print axioms uniform_edges
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
