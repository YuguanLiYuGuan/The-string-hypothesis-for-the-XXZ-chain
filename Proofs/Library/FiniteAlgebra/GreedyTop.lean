import XXZ.PhaseThreeGreedyCount

/-! Retain the same subsets after replacing Bⱼ by the original transfer
coefficient Aⱼ. Each correction is strictly cheaper, so the top term in
any linear dependence survives this triangular change. -/
open Matrix Finset Polynomial
noncomputable section
namespace XXZ.Step37.Reduce.Greedy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L i : ℕ} {B : ℕ → Matrix ι ι ℂ} {x : ℂ}

theorem correction (l : List ℕ) (hl : Valid L l) (x : ℂ) :
    word (forwardCoeff L x B) l - word B l ∈ below L B (cost L l) := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := valid_cons.mp hl
    specialize ih hl
    let f (j : ℕ) := (X^j * kappa x ^ (L-j)).coeff i • B j
    have hdiag : f i = B i := by
      simp [f,coeff_X_pow_mul',coeff_zero_eq_eval_zero,kappa]
    have hsum : forwardCoeff L x B i = B i + ∑ j ∈ (range (L+1)).erase i, f j := by
      rw [forwardCoeff_eq]
      change ∑ j ∈ range (L+1), f j = _
      rw [←add_sum_erase _ f (mem_range.mpr (Nat.lt_succ_of_le hi)), hdiag]
    rw [word_cons,word_cons,cost_cons,hsum,add_mul,add_sub_right_comm,← mul_sub]
    apply Submodule.add_mem _ (mul_below hi ih le_rfl)
    rw [Finset.sum_mul]
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨hne,_⟩ := mem_erase.mp hj
    rcases lt_or_gt_of_ne hne with hj|hj
    · unfold f
      rw [Matrix.smul_mul]
      apply Submodule.smul_mem
      have hm : word (forwardCoeff L x B) l ∈ below L B (cost L l + 1) := by
        have he : below L B (cost L l) ≤ below L B (cost L l + 1) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨v,hv,hc,rfl⟩
          exact ⟨v,hv,by omega,rfl⟩
        simpa only [sub_add_cancel] using Submodule.add_mem _ (he ih)
          (cheaper B hl (Nat.lt_succ_self (cost L l)))
      exact mul_below (hj.le.trans hi) hm (by have := score_strict hj hi;omega)
    · simp [f,coeff_X_pow_mul',not_le.mpr hj]

theorem chosen_independent (L : ℕ) (B : ℕ → Matrix ι ι ℂ) (x : ℂ) :
    LinearIndependent ℂ (fun s : Members L B =>
      word (forwardCoeff L x B) (indices s.val)) := by
  classical
  let a (s : Members L B) := word (forwardCoeff L x B) (indices s.val)
  let W (s : Members L B) := cost L (indices s.val)
  let b (s : Members L B) := word B (indices s.val)
  have hd (s) : a s - b s ∈ below L B (W s) := correction _ (valid_indices s) x
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  by_contra hi
  let S := univ.filter fun s => c s ≠ 0
  obtain ⟨j,hj,hmax⟩ := exists_max_image S W ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  have hj0 := (mem_filter.mp hj).2
  let H := below L B (W j)
  have hsum : (∑ k ∈ univ.erase j, c k • a k) ∈ H := by
    apply H.sum_mem
    intro k hk
    by_cases h : c k = 0
    · simp [h]
    have hl : W k < W j := by
      refine lt_of_le_of_ne (hmax k (mem_filter.mpr ⟨mem_univ _,h⟩)) ?_
      intro hkj
      exact (mem_erase.mp hk).1 (Subtype.ext (cost_eq
        ((mem_good _).mp k.property).1 ((mem_good _).mp j.property).1 hkj))
    have hle : below L B (W k) ≤ H := by
      refine Submodule.span_mono ?_
      rintro _ ⟨l,hv,hc,rfl⟩
      exact ⟨l,hv,hc.trans hl,rfl⟩
    exact H.smul_mem _ (by
      simpa only [b,sub_add_cancel] using H.add_mem (hle (hd k)) (cheaper B (valid_indices k) hl))
  change (∑ k, c k • a k) = 0 at he
  rw [←add_sum_erase _ _ (mem_univ j)] at he
  have hm : c j • a j ∈ H := by rw [eq_neg_of_add_eq_zero_left he];exact H.neg_mem hsum
  have h1 : a j ∈ H := by simpa only [inv_smul_smul₀ hj0] using H.smul_mem (c j)⁻¹ hm
  apply ((mem_good _).mp j.property).2
  change b j ∈ H
  simpa only [sub_sub_cancel] using H.sub_mem h1 (hd j)

end XXZ.Step37.Reduce.Greedy

