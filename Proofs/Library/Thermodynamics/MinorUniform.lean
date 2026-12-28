import XXZ.PhaseFourMinorPassing
import XXZ.PhaseFourGAngleGapUniform

/-! Step 70 (16), along arbitrary increasing subsequences. Uses the
counting and integrability estimates of GAngleGapUniform. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Volume
open Angles
variable {k : ℕ} {l M α C d ε : ℝ} {τ : ℕ → Measure ℝ} {N q : ℕ → ℕ} {X : ∀ i, Fin (q i) → ℝ}
theorem Centers.clipped_bound (h : Centers α k l M τ N X)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (hε : 0 < ε) (y : ℝ) :
    ∀ᶠ n in atTop, (∑ i ∈ (Finset.univ : Finset (Fin (q n))), clippedSingularity ε y (X n i))/N n
      < 2*C*singularityIntegral + 1 := by
  obtain ⟨g,hg⟩ := clippedSingularity_bounded hε y
  have hv := h.weak g
  simp_rw [hg] at hv
  exact hv.eventually_lt_const (lt_add_of_le_of_pos
    (prefix_clipped hα hρ hC hε y τ h.dominated) one_pos)


theorem Centers.normalized_bound (h : Centers α k l M τ N X)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (κ : Type*) [Fintype κ] (hd : 0 < d) (P : ℕ) (hN : Tendsto N atTop atTop) :
    ∀ᶠ n in atTop, ∀ (label : Fin (q n) → κ) (θ : Fin (q n) → ℝ) (a ψ : ℝ),
      ((Finset.univ : Finset (Fin (q n)))).card ≤ N n → Spaced ((Finset.univ : Finset (Fin (q n)))) label (X n) (2*N n/d) → 0 ≤ a →
      (∀ i ∈ (Finset.univ : Finset (Fin (q n))), 1/(N n:ℝ)^P ≤ ‖detX (X n i) (θ i) - detX a ψ‖) →
      (∑ i ∈ (Finset.univ : Finset (Fin (q n))), |normalizedLog (detX (X n i) (θ i)) (detX a ψ)|)
        ≤ omittedBound C * N n := by
  obtain ⟨ε,hε,he,ht⟩ := cutoff_scalar κ hd P
  obtain ⟨Y,hY,hc⟩ := real_centers_net (h.lower.le.trans h.ordered) hε
  have hy : ∀ᶠ n in atTop, ∀ y ∈ Y, (∑ i ∈ (Finset.univ : Finset (Fin (q n))), clippedSingularity (√ε) y (X n i))/N n
      < 2*C*singularityIntegral + 1 :=
    hY.eventually_all.mpr fun y _ => h.clipped_bound hα hC hρ (sqrt_pos.mpr hε) y
  have hx : ∀ᶠ n in atTop, (∑ i ∈ (Finset.univ : Finset (Fin (q n))), endpointTail 0 (X n i))/N n < 10*C + 1 := by
    have hb := prefix_endpointTail hα hρ hC le_rfl τ h.dominated
    simp only [neg_zero,zero_div,exp_zero] at hb
    exact (h.tail le_rfl).eventually_lt_const (by linarith)
  filter_upwards [hN.eventually (eventually_ge_atTop 1),hN.eventually ht,hy,hx,h.centers_mem]
    with n hn hu hv hw hm label θ a ψ hI hs ha hsep
  have hp : 0 < (N n:ℝ) := by exact_mod_cast hn
  obtain ⟨y,hY',hxy⟩ := hc a ha
  let D (i : Fin (q n)) := ‖detX (X n i) (θ i) - detX a ψ‖
  have hX (i : Fin (q n)) (_hi : i ∈ (Finset.univ : Finset (Fin (q n)))) : 0 ≤ X n i := h.lower.le.trans (hm i).1
  have h0 : (∑ i ∈ (Finset.univ : Finset (Fin (q n))), logCut ε (D i))/N n < 1 :=
    (hs.logCut_chain (by positivity) hX ha θ ψ hn hε he hsep).trans_lt hu
  have h1 (i : Fin (q n)) (hi : i ∈ (Finset.univ : Finset (Fin (q n)))) :
      |normalizedLog (detX (X n i) (θ i)) (detX a ψ)| ≤
        (log 2 + log 9) + endpointTail 0 (X n i) +
          2*clippedSingularity (√ε) y (X n i) + logCut ε (D i) := by
    have hD : 0 < D i := lt_of_lt_of_le (by positivity) (hsep i hi)
    have hh := XXZ.Step70.Angles.clipped_bound hε hD (detX_dist (hX i hi) ha (θ i) ψ).1 (hxy _ (hm i).2)
    have he' : X n i ≤ endpointTail 0 (X n i) := by
      unfold endpointTail endpointWeight
      exact le_max_of_le_left (by linarith [logMinus_nonneg (X n i)])
    exact (normalizedLog_bound (rootScale_bound (hX i hi) (θ i)) hD).trans
      (by unfold D at hh ⊢; linarith)
  have h2 : (((Finset.univ : Finset (Fin (q n)))).card:ℝ)*(log 2 + log 9) ≤ N n*(log 2 + log 9) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI)
      (add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num)))
  refine (Finset.sum_le_sum h1).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  rw [omittedBound]
  linarith [(div_lt_iff₀ hp).mp h0,(div_lt_iff₀ hp).mp hw,(div_lt_iff₀ hp).mp (hv y hY')]


end XXZ.Step70.Volume
end
