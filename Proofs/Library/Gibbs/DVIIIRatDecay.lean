import AnnalsGibbs.DVIIIRatRecovery

/-! Contraction on the rational quotient under an explicit one-site conservation identity, following PhaseFourSiteStripDecay/Uniform/Paths. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Metric

def factor (M : ℕ) (η v : ℂ) := 2 * ‖scalar M η v‖^2

theorem Shifts.scalar_ne (h : Shifts η v) (M : ℕ) : scalar M η v ≠ 0 :=
  mul_ne_zero (h _) (by simpa [S] using h 0)

theorem Shifts.factor_pos (h : Shifts η v) (M : ℕ) : 0 < factor M η v := by
  have hh := h.scalar_ne M
  unfold factor
  positivity

structure Conservation (η v : ℂ) (Q : EndSpace M → ℝ) : Prop where
  sum : ∀ G, (∑ i : Label, Q (localAction η v G i.1 i.2)) = factor M η v * Q G
  split : ∀ G, Q (residue G) = Q G - ‖G.trace‖^2/((M:ℝ)+1)

theorem Conservation.le (h : Conservation η v Q) (G : EndSpace M) :
    Q (residue G) ≤ Q G := by rw [h.split];exact sub_le_self _ (by positivity)

theorem Conservation.eq (h : Conservation η v Q) (he : Q (residue G) = Q G) :
    G.trace=0 ∧ residue G=G := by
  have ht : ‖G.trace‖ ^2 / ((M:ℝ)+1) = 0 := by rw [h.split] at he;linarith
  have hn : G.trace = 0 := by
    have hh := (div_eq_zero_iff.mp ht).resolve_right (by positivity)
    simpa using hh
  exact ⟨hn,by simp [residue,hn]⟩

theorem Silent.step (h₁ : G.trace=0)
    (h₂ : ∀ a b, Silent η v k (localAction η v G a b)) : Silent η v (k+1) G := by
  induction k with
  | zero => rw [silent_succ];exact ⟨h₁,h₂⟩
  | succ k ih =>
    rw [silent_succ]
    exact ⟨ih (fun a b => (h₂ a b).weaken (Nat.le_succ _)),h₂⟩

theorem Conservation.silent (h : Conservation η v Q) (hq : ∀ X, 0 ≤ Q X) (hg : Q G = 0)
    (k : ℕ) : Silent η v k G := by
  induction k generalizing G with
  | zero =>
    exact (h.eq (le_antisymm (h.le G) (by rw [hg];exact hq _))).1
  | succ k ih =>
    have hs := h.sum G
    rw [hg,mul_zero] at hs
    apply Silent.step (h.eq (le_antisymm (h.le G) (by rw [hg];exact hq _))).1
    intro a b
    exact ih ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq _)).mp hs (a,b) (mem_univ _))

def paths (η v : ℂ) (Q : EndSpace M → ℝ) (k : ℕ) : EndSpace M → ℝ :=
  Nat.rec (motive := fun _ => EndSpace M → ℝ) Q
    (fun _ F G => ∑ i : Label, F (residue (localAction η v G i.1 i.2))) k

theorem paths_zero (η v : ℂ) (Q : EndSpace M → ℝ) : paths η v Q 0 = Q := rfl

theorem paths_succ (η v : ℂ) (Q : EndSpace M → ℝ) (k : ℕ) (G : EndSpace M) :
    paths η v Q (k+1) G = ∑ i : Label, paths η v Q k (residue (localAction η v G i.1 i.2)) := rfl

theorem Conservation.bound (h : Conservation η v Q) (k : ℕ) (G : EndSpace M) :
    paths η v Q k G ≤ factor M η v ^ k * Q G := by
  induction k generalizing G with
  | zero => simp [paths_zero]
  | succ k ih =>
    have hf : 0 ≤ factor M η v := by unfold factor;positivity
    rw [paths_succ,pow_succ,mul_assoc,← h.sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (ih _).trans (mul_le_mul_of_nonneg_left
      (h.le _) (pow_nonneg hf k))

theorem equality (h : Conservation η v Q) (hv : Shifts η v)
    (he : paths η v Q k G = factor M η v ^ k * Q G) (ht : G.trace=0) :
    Silent η v k G := by
  induction k generalizing G with
  | zero => exact ht
  | succ k ih =>
    have hf := pow_pos (hv.factor_pos M) k
    rw [paths_succ,pow_succ,mul_assoc,← h.sum,Finset.mul_sum] at he
    have hle (i : Label) (_ : i ∈ (univ : Finset Label)) :
        paths η v Q k (residue (localAction η v G i.1 i.2)) ≤
          factor M η v ^ k * Q (localAction η v G i.1 i.2) :=
      (h.bound _ _).trans (mul_le_mul_of_nonneg_left (h.le _) hf.le)
    apply Silent.step ht
    intro a b
    have hh : paths η v Q k (residue (localAction η v G a b)) =
        factor M η v ^ k * Q (localAction η v G a b) :=
      (Finset.sum_eq_sum_iff_of_le hle).mp he (a,b) (mem_univ _)
    have hh' := h.bound k (residue (localAction η v G a b))
    rw [hh] at hh'
    obtain ⟨ht',hr⟩ := h.eq (le_antisymm (h.le _) (le_of_mul_le_mul_left hh' hf))
    rw [hr] at hh
    exact ih hh ht'

theorem strict {Q : EndSpace M → ℝ} (hc : Conservation η v Q)
    (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hv : Shifts η v)
    (hg : G ≠ 0) (ht : G.trace = 0) :
    paths η v Q (3*M) G < factor M η v ^ (3*M) * Q G :=
  lt_of_le_of_ne (hc.bound _ _) fun he => hg (recover hp hv (equality hc hv he ht))

theorem positive {Q : EndSpace M → ℝ} (hc : Conservation η v Q)
    (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hv : Shifts η v)
    (hq : ∀ X, 0 ≤ Q X) (hg : G ≠ 0) : 0 < Q G :=
  lt_of_le_of_ne (hq G) fun he => hg (recover hp hv (hc.silent hq he.symm (3*M)))

theorem action_continuous (M : ℕ) (η v : ℂ) (a b : Bool) :
    Continuous (fun G : EndSpace M => localAction η v G a b) := by
  apply continuous_matrix
  intro i j
  simp only [localAction_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      (continuous_apply_apply _ _).mul continuous_const)

theorem paths_continuous (hc : Continuous Q) (η v : ℂ) (k : ℕ) :
    Continuous (paths η v Q k) := by
  induction k with
  | zero => simpa [paths_zero] using hc
  | succ k ih =>
    change Continuous (fun G => paths η v Q (k+1) G)
    simp only [paths_succ]
    exact continuous_finsetSum _ fun i _ => ih.comp
      ((residue_continuous _).comp (action_continuous _ _ _ i.1 i.2))

theorem paths_smul (hQ : ∀ (c : ℂ) (G : EndSpace M), Q (c • G) = ‖c‖^2*Q G)
    (η v : ℂ) (k : ℕ) (c : ℂ) (G : EndSpace M) :
    paths η v Q k (c • G) = ‖c‖^2 * paths η v Q k G := by
  induction k generalizing G with
  | zero => exact hQ _ _
  | succ k ih =>
    rw [paths_succ,paths_succ,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : localAction η v (c • G) i.1 i.2 = c • localAction η v G i.1 i.2 := by
      simpa using localAction_linear η v i.1 i.2 c 0 G G
    have hr (X : EndSpace M) : residue (c • X) = c • residue X := by
      rw [residue,residue,trace_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul]
    rw [he,hr,ih]

theorem uniform (h : Conservation η v Q) (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0)
    (hv : Shifts η v) (hq : ∀ X, 0 ≤ Q X) (hc : Continuous Q)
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
    mul_pos (pow_pos (hv.factor_pos M) _) (positive h (fun j hj hk => hp j hj (by omega)) hv hq (hn G hG))
  have hf : ContinuousOn f S := (paths_continuous hc η v (3*M)).continuousOn.div
    (continuous_const.mul hc).continuousOn fun G hG => (hd G hG).ne'
  have hb : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ G ∈ S, f G ≤ c := by
    by_cases hs' : S.Nonempty
    · obtain ⟨G,hG,hmax⟩ := hs.exists_isMaxOn hs' hf
      refine ⟨max 0 (f G),le_max_left _ _,max_lt zero_lt_one ?_,fun _ hX =>
        (hmax hX).trans (le_max_right _ _)⟩
      exact (div_lt_one (hd G hG)).mpr (strict h (fun j hj hk => hp j hj (by omega)) hv (hn G hG) hG.2)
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

variable {r C : ℝ}

theorem paths_add_le (h : ∀ G : EndSpace M, G.trace=0 → paths η v Q (3*M) G ≤ C*Q G)
    (k : ℕ) (G : EndSpace M) (hg : G.trace=0) :
    paths η v Q (k+3*M) G ≤ C * paths η v Q k G := by
  induction k generalizing G with
  | zero => rw [zero_add];exact h G hg
  | succ k ih =>
    rw [Nat.succ_add,paths_succ,paths_succ,Finset.mul_sum]
    exact sum_le_sum fun i _ => ih _ (residue_trace _)

theorem Conservation.blocks (h : Conservation η v Q) (hm : 0<M) (hr : 0 ≤ r)
    (hb : ∀ G : EndSpace M, G.trace=0 → paths η v Q (3*M) G ≤
      r*(factor M η v ^ (3*M)*Q G)) (k : ℕ) (G : EndSpace M) (hg : G.trace=0) :
    paths η v Q k G ≤ r^(k/(3*M)) * factor M η v^k * Q G := by
  have hf : 0 ≤ factor M η v := by unfold factor;positivity
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases he : k < 3*M
    · rw [Nat.div_eq_of_lt he,pow_zero,one_mul]
      exact h.bound k G
    have hh (X : EndSpace M) (hx : X.trace=0) : paths η v Q (3*M) X ≤
        (r*factor M η v^(3*M)) * Q X := by rw [mul_assoc];exact hb X hx
    let l := k-3*M
    have hl : k = l+3*M := by unfold l;omega
    have hg' := ih l (by omega)
    rw [hl,Nat.add_div_right _ (by omega),pow_add (factor M η v),pow_succ r]
    exact (paths_add_le hh l G hg).trans
      ((mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ r*factor M η v^(3*M))).trans_eq
        (by ring))

theorem physical_blocks {x t : ℝ} (hx : x ≠ 0) (hm : 0 < M)
    (hc : Conservation I (pt M x t) Q) (hn : ∀ G, 0 ≤ Q G) (hq : Continuous Q)
    (hs : ∀ (c : ℂ) (G : EndSpace M), Q (c • G) = ‖c‖^2*Q G) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ n (G : EndSpace M), G.trace = 0 →
      paths I (pt M x t) Q n G / factor M I (pt M x t)^n ≤
        B * Real.exp (-γ*n) * Q G := by
  have hv := pt_shifts M t hx
  obtain ⟨r,hr,hr',hw⟩ := uniform hc (fun j hj _ => p_ne j hj) hv hn hq hs
  obtain ⟨B,γ,hB,hγ,hb⟩ := geometric_blocks (N:=3*M) hr hr' (by omega)
  refine ⟨B,γ,hB,hγ,?_⟩
  intro n G hg
  have hf := pow_pos (hv.factor_pos M) n
  apply (div_le_iff₀ hf).mpr
  refine (hc.blocks hm hr hw n G hg).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb n) hf.le) (hn G)).trans_eq (by ring)

#print axioms Shifts.scalar_ne
#print axioms Shifts.factor_pos
#print axioms Conservation.le
#print axioms Conservation.eq
#print axioms Silent.step
#print axioms Conservation.silent
#print axioms paths_zero
#print axioms paths_succ
#print axioms Conservation.bound
#print axioms equality
#print axioms strict
#print axioms positive
#print axioms action_continuous
#print axioms paths_continuous
#print axioms paths_smul
#print axioms uniform
#print axioms paths_add_le
#print axioms Conservation.blocks
#print axioms physical_blocks
end XXZ.AnnalsGibbs.Product.Rational
end