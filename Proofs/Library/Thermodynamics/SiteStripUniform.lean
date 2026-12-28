import XXZ.PhaseFourSiteStripDecay

/-! At a fixed regular point a single loss works for every
auxiliary matrix. The finite-dimensional sphere is compact. -/
noncomputable section
open Matrix Complex Finset Metric
open scoped Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion.Spin
variable {M k : ℕ} {η v : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}

theorem action_continuous (M : ℕ) (η v : ℂ) (a b : Bool) :
    Continuous (fun G : EndSpace M => localAction η v G a b) := by
  apply continuous_matrix
  intro i j
  simp only [localAction_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      (continuous_apply_apply _ _).mul continuous_const)

theorem trace_continuous (M : ℕ) : Continuous (fun G : EndSpace M => G.trace) :=
  continuous_finsetSum _ fun i _ => continuous_apply_apply i i

theorem residue_continuous (M : ℕ) : Continuous (residue (M:=M)) := by
  apply continuous_matrix
  intro i j
  simp only [residue,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact (continuous_apply_apply i j).sub (((trace_continuous M).div_const _).mul continuous_const)

theorem paths_continuous (hc : Continuous Q) (η v : ℂ) (k : ℕ) :
    Continuous (paths η v Q k) := by
  induction k with
  | zero => simpa [paths] using hc
  | succ k ih =>
    change Continuous (fun G => paths η v Q (k+1) G)
    simp only [paths]
    exact continuous_finsetSum _ fun i _ => ih.comp
      ((residue_continuous _).comp (action_continuous _ _ _ i.1 i.2))

theorem paths_smul (hQ : ∀ (c : ℂ) (G : EndSpace M), Q (c • G) = ‖c‖^2*Q G)
    (η v : ℂ) (k : ℕ) (c : ℂ) (G : EndSpace M) :
    paths η v Q k (c • G) = ‖c‖^2 * paths η v Q k G := by
  induction k generalizing G with
  | zero => exact hQ _ _
  | succ k ih =>
    rw [paths,paths,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : localAction η v (c • G) i.1 i.2 = c • localAction η v G i.1 i.2 := by
      simpa using localAction_linear η v i.1 i.2 c 0 G G
    have hr (X : EndSpace M) : residue (c • X) = c • residue X := by
      rw [residue,residue,trace_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul]
    rw [he,hr,ih]

theorem Conservation.uniform (h : Conservation η v Q) (hp : Regular M η)
    (hi : η.re=0) (hv : v.re≠0) (hq : ∀ X, 0 ≤ Q X) (hc : Continuous Q)
    (hQ : ∀ (c : ℂ) (G : EndSpace M), Q (c • G) = ‖c‖^2*Q G) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ G : EndSpace M, G.trace=0 →
      paths η v Q (3*M) G ≤ c*(factor M η v ^(3*M)*Q G) := by
  let S := sphere (0:EndSpace M) 1 ∩ {G : EndSpace M | G.trace=0}
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq (trace_continuous M) continuous_const)
  let f := fun G => paths η v Q (3*M) G / (factor M η v ^(3*M)*Q G)
  have hn (G) (hG : G ∈ S) : G ≠ (0:EndSpace M) := by
    have h₀ := hG.1
    intro e
    simp [e] at h₀
  have hd (G) (hG : G ∈ S) : 0 < factor M η v^(3*M)*Q G :=
    mul_pos (pow_pos (factor_pos M hi hv) _) (h.positive hp hi hv hq (hn G hG))
  have hf : ContinuousOn f S := (paths_continuous hc η v (3*M)).continuousOn.div
    (continuous_const.mul hc).continuousOn fun G hG => (hd G hG).ne'
  have hb : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ G ∈ S, f G ≤ c := by
    by_cases hs' : S.Nonempty
    · obtain ⟨G,hG,hmax⟩ := hs.exists_isMaxOn hs' hf
      refine ⟨max 0 (f G),le_max_left _ _,max_lt zero_lt_one ?_,fun _ hX =>
        (hmax hX).trans (le_max_right _ _)⟩
      exact (div_lt_one (hd G hG)).mpr (h.strict hp hi hv (hn G hG) hG.2)
    exact ⟨0,le_rfl,zero_lt_one,fun G hG => (hs' ⟨G,hG⟩).elim⟩
  obtain ⟨c,hc₁,hc₂,hb⟩ := hb
  refine ⟨c,hc₁,hc₂,fun G hG => ?_⟩
  by_cases e : G=0
  · subst G
    have h₁ : Q 0=0 := by simpa using hQ 0 0
    have h₂ : paths η v Q (3*M) 0=0 := by simpa using paths_smul hQ η v (3*M) 0 0
    simp [h₁,h₂]
  let b := (‖G‖:ℂ)⁻¹
  have he := norm_pos_iff.mpr e
  have h₁ : b • G ∈ S := by
    refine ⟨?_,by rw [Set.mem_ofPred_eq,trace_smul,hG,smul_zero]⟩
    rw [mem_sphere,dist_zero_right,norm_smul,show ‖b‖=‖G‖⁻¹ by simp [b],
      inv_mul_cancel₀ he.ne']
  have h₂ := (div_le_iff₀ (hd _ h₁)).mp (hb _ h₁)
  rw [paths_smul hQ,hQ] at h₂
  have h₃ : 0 < ‖b‖^2 := by rw [show ‖b‖=‖G‖⁻¹ by simp [b]];positivity
  apply le_of_mul_le_mul_left _ h₃
  exact h₂.trans_eq (by ring)

end XXZ.Step61.Site.Fusion.Spin
end

