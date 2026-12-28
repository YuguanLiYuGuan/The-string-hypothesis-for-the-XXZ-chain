import StringsIX.ClusterIXDenominator
import StringsIX.ClusterIXExtend

/-! Uniform versions of both finite-interval estimates. All transfer
data live on the same normed space, and only the real parameter family
is used. Neither the constants in the powers nor lower bounds on the
finite-volume partition factors are assumed uniform. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
variable {V : ι → Transfer E}
variable {F : Transfer E} {r : Bool}

def enlarged (C : ℝ) := 1+C+C*C

theorem enlarged_le (_hc : 0 ≤ C) : C ≤ enlarged C := by
  unfold enlarged
  nlinarith

theorem extended_left (h : ‖F.left‖ ≤ C) (_hc : 0 ≤ C) :
    ‖(extended F).left‖ ≤ enlarged C := by
  have hl : ‖F.left.comp (ContinuousLinearMap.fst ℂ E ℂ)‖ ≤ C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans h)
  exact (norm_add_le _ _).trans ((add_le_add hl (ContinuousLinearMap.norm_snd_le ℂ E ℂ)).trans
    (by unfold enlarged;nlinarith))

theorem extended_right (h : ‖F.left‖ ≤ C) (hr : ‖F.right‖ ≤ C) (hc : 0 ≤ C) :
    ‖(extended F).right‖ ≤ enlarged C := by
  change ‖(F.right,1 - F.left F.right)‖ ≤ _
  rw [Prod.norm_def]
  refine max_le (hr.trans (enlarged_le hc)) ((norm_sub_le _ _).trans ?_)
  rw [norm_one]
  refine (add_le_add_right ((F.left.le_opNorm _).trans
    (mul_le_mul h hr (norm_nonneg _) hc)) 1).trans ?_
  unfold enlarged
  linarith

theorem extended_gap (h : Family.Bounds F C γ) (n : ℕ) :
    ‖(extended F).T^n - (extended F).P‖ ≤ enlarged C * Real.exp (-γ*n) := by
  have hc := zero_le_one.trans h.one
  change ‖(liftOp F.T)^n - liftOp F.P‖ ≤ _
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [pow_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    exact (add_le_add le_rfl ((lift_norm _).trans h.projection)).trans
      (le_add_of_nonneg_right (mul_nonneg hc hc))
  rw [lift_positive F.T hn,←lift_sub]
  exact (lift_norm _).trans ((h.gap n).trans
    (mul_le_mul_of_nonneg_right (enlarged_le hc) (Real.exp_pos _).le))

theorem extended_estimate (h : Family.Bounds F C γ) :
    Estimates (extended F) (enlarged C) γ := by
  have hc := zero_le_one.trans h.one
  have he := enlarged_le hc
  refine ⟨⟨h.pos,extend_rank h.rank,extended_gap h,by rw [extended_amp];exact h.leading⟩,
    h.one.trans he,extended_left h.left hc,extended_right h.left h.right hc,
    (lift_norm _).trans (h.projection.trans he),?_,?_,?_⟩
  · intro n
    rcases n.eq_zero_or_pos with rfl|hn
    · rw [pow_zero,norm_one];exact h.one.trans he
    change ‖liftOp F.T ^ n‖ ≤ _
    rw [lift_positive F.T hn]
    exact (lift_norm _).trans ((h.powers n).trans he)
  · intro n
    rcases n.eq_zero_or_pos with rfl|hn
    · rw [extended_zero,inv_one,norm_one];exact h.one.trans he
    rw [extended_pos _ hn]
    exact (h.normal _ hn).trans he
  rw [extended_amp]
  exact h.limit.trans he

variable [Nonempty ι] [CompleteSpace E] [Nontrivial E]

theorem Family.estimates (h : Family V) (hf : ∀ n : ℕ, 0 < n → ∀ t, factor (V t) n ≠ 0) :
    ∃ B γ : ℝ, 1 ≤ B ∧ 0 < γ ∧ ∀ t, Estimates (extended (V t)) B γ := by
  obtain ⟨C,γ,hc,hg,hA⟩ := h.approximation
  obtain ⟨M,hM⟩ := h.bounds hc hg hA hf
  obtain ⟨s⟩ := ‹Nonempty ι›
  exact ⟨_,_,(extended_estimate (hM s)).one,hg,fun t => extended_estimate (hM t)⟩

theorem Family.intervals (h : Family V) {L : ι → Product.State}
    (hl : ∀ t n, IsSelfAdjoint (L t n)) (hd : 0 ≤ D)
    (A : ∀ t, Representation (L t) r (V t) D) :
    ∃ K γ : ℝ, 1 ≤ K ∧ 0 < γ ∧ ∀ t,
      (∀ X : (k : ℕ) → Physical (k+1), (∀ k, Preserves (X k)) →
        OnePoint (L t) (translates r X) (bulkMean (L t) (translates r X)) K γ) ∧
      ∀ n, TwoPoint (L t n) K γ := by
  have hz : ∀ n : ℕ, 0 < n → ∀ t, factor (V t) n ≠ 0 :=
    fun _ hn t => ((A t).nonzero (hl t) hn).2
  obtain ⟨B,γ,_,hg,hB⟩ := h.estimates hz
  refine ⟨base B D,γ,base_one B D,hg,fun t => ⟨?_,?_⟩⟩
  · exact fun _ hx => (A t).extend.one_bulk (hl t) (hB t) hd hx
  exact (A t).extend.two_point (hl t) (hB t) hd

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.enlarged_le
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extended_left
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extended_right
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extended_gap
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extended_estimate
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Family.estimates
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Family.intervals
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
