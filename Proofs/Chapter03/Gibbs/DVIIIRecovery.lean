import AnnalsGibbs.StripVII

/-! Generalize ProductRecovery and PhaseFourSiteStripDecay/Uniform to arbitrary nonzero shifted factors. No assumption on the real part of the anisotropy. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 1100000
variable {M k : ℕ} {η v w : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}

open Paper117B.Periodic Recovery Metric

def Shifts (η v : ℂ) := ∀ j, S η v j ≠ 0

theorem Shifts.scalar_ne (h : Shifts η v) (M : ℕ) : scalar M η v ≠ 0 :=
  mul_ne_zero (h _) (by simpa [S] using h 0)

theorem Shifts.factor_pos (h : Shifts η v) (M : ℕ) : 0 < factor M η v := by
  have hh := h.scalar_ne M
  unfold factor
  positivity

theorem lower (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hv : Shifts η v)
    (h : Silent η v (2*M+k) G) (i j : Fin (M+1)) (e : i.val=j.val+k) : G i j=0 := by
  induction k generalizing G i j with
  | zero =>
    rw [show i=j from Fin.ext e]
    exact diagonal_all hp h _
  | succ k ih =>
    rw [←Nat.add_assoc,Silent] at h
    have hh (i j : Fin (M+1)) (he : i.val=j.val+(k+1))
        (h₀ : incoming η (j,false) = 0 ∨ G (lowerIndex i) (lowerIndex j)=0) :
        G i j = 0 := by
      have hv' := ih (h.2 true false) (lowerIndex i) j (by simp [lowerIndex];omega)
      rw [action_lower,show higherIndex (lowerIndex i)=i from
        Fin.ext (by simp [lowerIndex,higherIndex];omega)] at hv'
      have hz : S η (v+η) (M-(M-(lowerIndex i).val)) * incoming η (j,false) *
          G (lowerIndex i) (lowerIndex j) = 0 := by
        rcases h₀ with h₀|h₀ <;> simp [h₀]
      rw [hz,neg_zero,zero_add] at hv'
      have hs : S η v j.val ≠ 0 := hv _
      exact (mul_eq_zero.mp hv').resolve_left (mul_ne_zero
        (hp _ (by simp [lowerIndex];omega) (by omega)) hs)
    induction j using Fin.induction generalizing i with
    | zero => exact hh i 0 e (.inl (by simp [incoming,depth]))
    | succ j hj =>
      apply hh i j.succ e
      right
      have h₁ : lowerIndex j.succ = j.castSucc := by ext;simp [lowerIndex]
      rw [h₁]
      exact hj (lowerIndex i) (by simp [lowerIndex] at *;omega)

theorem upper (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hv : Shifts η v)
    (h : Silent η v (2*M+k) G) (i j : Fin (M+1)) (e : j.val=i.val+k) : G i j=0 := by
  induction k generalizing G i j with
  | zero =>
    rw [show j=i from Fin.ext e]
    exact diagonal_all hp h _
  | succ k ih =>
    rw [←Nat.add_assoc,Silent] at h
    have hh (i j : Fin (M+1)) (he : j.val=i.val+(k+1))
        (h₀ : p η i.val = 0 ∨ G (lowerIndex i) (lowerIndex j)=0) :
        G i j = 0 := by
      have hv' := ih (h.2 false true) i (lowerIndex j) (by simp [lowerIndex];omega)
      rw [action_upper,show higherIndex (lowerIndex j)=j from
        Fin.ext (by simp [lowerIndex,higherIndex];omega)] at hv'
      have hz : p η i.val * S η v (M-(lowerIndex j).val) * G (lowerIndex i) (lowerIndex j) = 0 := by
        rcases h₀ with h₀|h₀ <;> simp [h₀]
      rw [hz,add_zero,neg_eq_zero] at hv'
      have hs : S η (v+η) (M-i.val) ≠ 0 := by
        rw [S,add_right_comm,← s_succ]; exact hv _
      have hn : incoming η (lowerIndex j,true) ≠ 0 := by
        simp only [incoming,depth,ite_true,lowerIndex]
        rw [ite_eq_right (by omega : M-(j.val-1)≠0)]
        exact hp _ (by omega) (by omega)
      exact (mul_eq_zero.mp hv').resolve_left (mul_ne_zero hs hn)
    induction i using Fin.induction generalizing j with
    | zero => exact hh 0 j e (.inl (p_zero η))
    | succ i hi' =>
      apply hh i.succ j e
      right
      have h₁ : lowerIndex i.succ = i.castSucc := by ext;simp [lowerIndex]
      rw [h₁]
      exact hi' (lowerIndex j) (by simp [lowerIndex] at *;omega)

theorem recover (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hv : Shifts η v)
    (h : Silent η v (3*M) G) : G=0 := by
  ext i j
  rcases le_total j.val i.val with hij|hij
  · exact lower hp hv (h.weaken (by omega : 2*M+(i.val-j.val)≤3*M)) i j (by omega)
  exact upper hp hv (h.weaken (by omega : 2*M+(j.val-i.val)≤3*M)) i j (by omega)


theorem equality (h : Conservation η v Q) (hv : Shifts η v)
    (he : paths η v Q k G = factor M η v ^ k * Q G) (ht : G.trace=0) :
    Silent η v k G := by
  induction k generalizing G with
  | zero => exact ht
  | succ k ih =>
    have hf := pow_pos (hv.factor_pos M) k
    rw [paths,pow_succ,mul_assoc,← h.sum,Finset.mul_sum] at he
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

theorem uniform (h : Conservation η v Q) (hp : Regular M η)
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

#print axioms Shifts.scalar_ne
#print axioms Shifts.factor_pos
#print axioms lower
#print axioms upper
#print axioms recover
#print axioms equality
#print axioms strict
#print axioms positive
#print axioms uniform
end XXZ.AnnalsGibbs.Product.Sine
end