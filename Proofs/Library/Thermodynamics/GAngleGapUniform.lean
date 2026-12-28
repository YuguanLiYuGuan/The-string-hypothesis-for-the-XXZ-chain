import XXZ.PhaseFourGAngleGapOmitted
import XXZ.PhaseFourGAngleGapEstimate

/-! Step 70, step70_det.md §5.1. The constant in the estimate for
one omitted root is independent of the compact window. A threshold for
the size may depend on the chosen window, spacing and separation. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angles

variable {k : ℕ} {l M α C d : ℝ} {τ : ℕ → Measure ℝ} {J : ℕ → Type*}
    {I : ∀ n, Finset (J n)} {X : ∀ n, J n → ℝ}

def omittedBound (C : ℝ) := (log 2 + log 9) + (10*C+1) + 2*(2*C*singularityIntegral+1) + 1

theorem omittedBound_nonneg (hC : 0 ≤ C) : 0 ≤ omittedBound C := by
  have h1 := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have h2 := log_nonneg (show (1:ℝ) ≤ 9 by norm_num)
  have h3 := singularityIntegral_nonneg
  unfold omittedBound
  positivity

theorem cutoff_scalar (κ : Type*) [Fintype κ] (hd : 0 < d) (P : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      (Fintype.card κ:ℝ) * (8*(2*n/d)/n*√ε + P*log n/n) < 1 := by
  have ht : Tendsto (fun ε : ℝ => (Fintype.card κ:ℝ)*(16/d)*√ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sqrt_zero,mul_zero] using
      ((continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
        ((Fintype.card κ:ℝ)*(16/d))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨ε,hε,he,hb⟩ := (hpos.and (hsmall.and (ht.eventually_lt_const zero_lt_one))).exists
  refine ⟨ε,hε,he.le,?_⟩
  have hu : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => (Fintype.card κ:ℝ)*(16/d*√ε+P*(log n/n)))
      atTop (𝓝 ((Fintype.card κ:ℝ)*(16/d)*√ε)) := by
    simpa only [mul_zero,add_zero,mul_assoc] using
      ((hu.const_mul (P:ℝ)).const_add (16/d*√ε)).const_mul (Fintype.card κ:ℝ)
  filter_upwards [eventually_ge_atTop 1,hv.eventually_lt_const hb] with n hn hh
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have heq : 8*(2*(n:ℝ)/d)/n = 16/d := by field_simp; ring
  rw [heq,mul_div_assoc]
  exact hh

theorem WindowCenters.normalized_bound (h : WindowCenters α k l M τ I X)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (κ : Type*) [Fintype κ] (hd : 0 < d) (P : ℕ) :
    ∀ᶠ n in atTop, ∀ (label : J n → κ) (θ : J n → ℝ) (a ψ : ℝ),
      (I n).card ≤ n → Spaced (I n) label (X n) (2*n/d) → 0 ≤ a →
      (∀ i ∈ I n, 1/(n:ℝ)^P ≤ ‖detX (X n i) (θ i) - detX a ψ‖) →
      (∑ i ∈ I n, |normalizedLog (detX (X n i) (θ i)) (detX a ψ)|)
        ≤ omittedBound C * n := by
  obtain ⟨ε,hε,he,ht⟩ := cutoff_scalar κ hd P
  obtain ⟨Y,hY,hc⟩ := real_centers_net (h.lower.le.trans h.ordered) hε
  have hy : ∀ᶠ n in atTop, ∀ y ∈ Y, (∑ i ∈ I n, clippedSingularity (√ε) y (X n i))/n
      < 2*C*singularityIntegral + 1 :=
    hY.eventually_all.mpr fun y _ => h.clipped_bound hα hC hρ (sqrt_pos.mpr hε) y
  have hx : ∀ᶠ n in atTop, (∑ i ∈ I n, endpointTail 0 (X n i))/n < 10*C + 1 := by
    have hb := prefix_endpointTail hα hρ hC le_rfl τ h.dominated
    simp only [neg_zero,zero_div,exp_zero] at hb
    exact (h.tendsto_tail le_rfl).eventually_lt_const (by linarith)
  filter_upwards [eventually_ge_atTop 1,ht,hy,hx,h.centers_mem]
    with n hn hu hv hw hm label θ a ψ hI hs ha hsep
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨y,hY',hxy⟩ := hc a ha
  let D (i : J n) := ‖detX (X n i) (θ i) - detX a ψ‖
  have hX (i : J n) (hi : i ∈ I n) : 0 ≤ X n i := h.lower.le.trans (hm i hi).1
  have h0 : (∑ i ∈ I n, logCut ε (D i))/n < 1 :=
    (hs.logCut_chain (by positivity) hX ha θ ψ hn hε he hsep).trans_lt hu
  have h1 (i : J n) (hi : i ∈ I n) :
      |normalizedLog (detX (X n i) (θ i)) (detX a ψ)| ≤
        (log 2 + log 9) + endpointTail 0 (X n i) +
          2*clippedSingularity (√ε) y (X n i) + logCut ε (D i) := by
    have hD : 0 < D i := lt_of_lt_of_le (by positivity) (hsep i hi)
    have hh := XXZ.Step70.Angles.clipped_bound hε hD (detX_dist (hX i hi) ha (θ i) ψ).1 (hxy _ (hm i hi).2)
    have he' : X n i ≤ endpointTail 0 (X n i) := by
      unfold endpointTail endpointWeight
      exact le_max_of_le_left (by linarith [logMinus_nonneg (X n i)])
    exact (normalizedLog_bound (rootScale_bound (hX i hi) (θ i)) hD).trans
      (by unfold D at hh ⊢; linarith)
  have h2 : ((I n).card:ℝ)*(log 2 + log 9) ≤ n*(log 2 + log 9) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI)
      (add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num)))
  refine (Finset.sum_le_sum h1).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  rw [omittedBound]
  linarith [(div_lt_iff₀ hp).mp h0,(div_lt_iff₀ hp).mp hw,(div_lt_iff₀ hp).mp (hv y hY')]

end XXZ.Step70.Angles
end

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles.Gaps

def members {ι : Type*} (S : Finset ι) (u : ι → ℕ) : Finset (Σ _ : ι, ℕ) :=
  S.sigma (fun i => Finset.range (u i))

theorem omittedCost_members {ι : Type*} {S : Finset ι} {u : ι → ℕ} {A : ℝ}
    (f : ι → ℕ → ℝ)
    (h : ∀ w : (Σ _ : ι, ℕ) → ℕ, (∀ i ∈ members S u, w i ≤ u i.1) →
      (∑ i ∈ members S u, |f i.1 (w i)|) ≤ A) :
    (∑ i ∈ S, omittedCost (u i) (f i)) ≤ 4*A := by
  have h0 := h (fun _ => 0) (fun _ _ => Nat.zero_le _)
  have h1 := h (fun _ => 1) (by
    intro i hi
    have hr := Finset.mem_range.mp (Finset.mem_sigma.mp hi).2
    exact Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt hr))
  have h2 := h (fun i => i.2+1) (fun _ hi =>
    Nat.succ_le_iff.mpr (Finset.mem_range.mp (Finset.mem_sigma.mp hi).2))
  simp only [members,Finset.sum_sigma,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at h0 h1 h2
  simp only [omittedCost,Finset.sum_add_distrib,mul_add,← Finset.mul_sum]
  linarith

variable {k : ℕ} {l M α C d : ℝ} {τ : ℕ → Measure ℝ} {J : ℕ → Type*}
    {S : ∀ n, Finset (J n)} {x : ∀ n, J n → ℝ} {u : ∀ n, J n → ℕ}

theorem omittedCost_uniform (h : WindowCenters α k l M τ
    (fun n => members (S n) (u n)) (fun n i => x n i.1))
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (κ : Type*) [Fintype κ] (hd : 0 < d) (P : ℕ) :
    ∀ᶠ n in atTop, ∀ (label : (Σ _ : J n, ℕ) → κ) (θ : J n → ℕ → ℝ) (a ψ : ℝ),
      (∑ i ∈ S n, u n i) ≤ n →
      Spaced (members (S n) (u n)) label (fun i => x n i.1) (2*n/d) → 0 ≤ a →
      (∀ i ∈ S n, ∀ j ≤ u n i, 1/(n:ℝ)^P ≤ ‖detX (x n i) (θ i j) - detX a ψ‖) →
      (∑ i ∈ S n, omittedCost (u n i)
        (fun j => normalizedLog (detX (x n i) (θ i j)) (detX a ψ))) ≤ 4*omittedBound C*n := by
  filter_upwards [h.normalized_bound hα hC hρ κ hd P] with n hn label θ a ψ hI hs ha hsep
  rw [mul_assoc]
  refine omittedCost_members _ ?_
  intro w hw
  have hcard : (members (S n) (u n)).card ≤ n := by
    simpa only [members,Finset.card_sigma,Finset.card_range] using hI
  exact hn label (fun i => θ i.1 (w i)) a ψ hcard hs ha fun i hi =>
    hsep _ (Finset.mem_sigma.mp hi).1 _ (hw i hi)

open scoped ComplexConjugate

def omittedTerm {γ ι : Type*} (a ψ : γ → ℝ) (β : ℝ) (x : ι → ℝ) (R : ι → DetRow)
    (j : γ) (i : ι) (k : ℕ) :=
  normalizedLog (detX (x i) (edgeAngle (R i) β k - π*β)) (detX (a j) (ψ j))

/-- Equation (17) for a fixed window gives the same estimate for
all omitted roots, including roots whose coordinates may depend on n.
Only the last term is multiplied by the maximum string length. -/
theorem window_comparison {R : ∀ n, J n → DetRow}
    (h : WindowCenters α k l M τ (fun n => members (S n) (fun i => (R n i).len))
      (fun n i => x n i.1))
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (κ γ : Type*) [Fintype κ] (hd : 0 < d) (P : ℕ) :
    ∀ᶠ n in atTop, ∀ (label : (Σ _ : J n, ℕ) → κ)
      (T : Finset γ) (a ψ : γ → ℝ) (β K δ : ℝ) (U : ℂ → ℝ) (g : J n → ℕ → ℝ),
      0 ≤ K → 0 ≤ δ → (∀ z, U (conj z) = U z) →
      (∀ i ∈ S n, ∃ m : ℤ, (R n i).phase = π*m) →
      (∀ i ∈ S n, 0 < x n i) → (∀ i ∈ S n, ((R n i).len : ℝ) ≤ K) →
      (∑ i ∈ S n, (R n i).len) ≤ n →
      Spaced (members (S n) (fun i => (R n i).len)) label (fun i => x n i.1) (2*n/d) →
      (∀ j ∈ T, 0 ≤ a j) →
      (∀ j ∈ T, ∀ i ∈ S n, ∀ s ≤ (R n i).len,
        1/(n:ℝ)^P ≤ ‖detX (x n i) (edgeAngle (R n i) β s - π*β) - detX (a j) (ψ j)‖) →
      (∀ i ∈ S n, Balance (R n i).len (g i) (nodeLog (R n i) β (x n i))
        (nodePotential U (R n i) β (x n i))
        (fun s => (∑ j ∈ T, omittedTerm a ψ β (x n) (R n) j i s)/n) δ) →
      |(∑ i ∈ S n, rowObserved (R n i) β (x n i) U (g i))/n -
        (∑ i ∈ S n, rowMain (R n i) β (x n i) U)/n| ≤
        (4*omittedBound C)*(T.card/n) + K*δ := by
  filter_upwards [eventually_gt_atTop 0,omittedCost_uniform h hα hC hρ κ hd P]
    with n hn hb label T a ψ β K δ U g hK hδ hU hr hx hsize hI hs ha hsep hg
  refine finite_window (R n) (x n) β U g (omittedTerm a ψ β (x n) (R n))
    (Nat.cast_pos.mpr hn) hK hδ hU hr hx hsize (by exact_mod_cast hI) ?_ hg
  exact fun j hj => hb label (fun i s => edgeAngle (R n i) β s - π*β)
    (a j) (ψ j) hI hs (ha j hj) (hsep j hj)

end XXZ.Step70.Angles.Gaps
end
