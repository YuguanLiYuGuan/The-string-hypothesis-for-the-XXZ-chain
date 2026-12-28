import XXZ.PhaseFourGAngleRate

/-! Step 69 §1. Positivity of every nonzero subtraction term. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

theorem strictMonoOn_dH : StrictMonoOn dH (Ioo (0:ℝ) 1) := by
  intro x hx y hy h
  have hxy := pow_lt_pow_left₀ h hx.1.le (show (2:ℕ) ≠ 0 by decide)
  have he (n : ℕ) :
      4*x^2 / ((n+1:ℝ)^2 - x^2) < 4*y^2 / ((n+1:ℝ)^2 - y^2) := by
    have hn : y < (n+1:ℝ) := by linarith [hy.2,Nat.cast_nonneg (α := ℝ) n]
    have hd := pow_lt_pow_left₀ hn hy.1.le (show (2:ℕ) ≠ 0 by decide)
    exact lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith only [hxy])
      (sub_pos.mpr (hxy.trans hd))) (div_le_div_of_nonneg_left (by positivity)
        (sub_pos.mpr hd) (by linarith))
  have hh : J x < J y := hasSum_lt (fun n => (he n).le) (he 0) (J_series hx) (J_series hy)
  exact (sub_lt_sub_iff_right _).mp hh

theorem D_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a < 1) : 0 < D a b := by
  let F := fun t => H (a-b+t) - H t
  have hd (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt F (dH (a-b+t) - dH t) t := by
    have h1 := hasDerivAt_H (show a-b+t ∈ Ico (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    have h2 := hasDerivAt_H (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1, by linarith [ht.2]⟩)
    simpa only [F, Function.comp_def, mul_one] using
      (h1.comp t ((hasDerivAt_id' t).const_add (a-b))).fun_sub h2
  have hinc : StrictMonoOn F (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv, sub_pos]
    rw [interior_Icc] at ht
    exact strictMonoOn_dH ⟨ht.1,by linarith [ht.2]⟩
      ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by linarith)
  have h := hinc (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  unfold D
  simpa only [F,add_zero,sub_add_cancel,H_zero,sub_zero] using (sub_pos.mpr h : 0 < F b - F 0)

theorem term_nonneg {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {a b : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (k : ℕ) : 0 ≤ term k u v a b := by
  induction k generalizing u v a b with
  | zero =>
    rcases lt_trichotomy a b with h | h | h
    · rw [term,ite_eq_right (not_le.mpr h)]
      exact mul_nonneg (w_pos hv hu).le (D_pos ha.1 h hb.2).le
    · rw [h,term_tie 0 _ _ hb.1.le]
    · rw [term,ite_eq_left h.le]
      exact mul_nonneg (w_pos hu hv).le (D_pos hb.1 h ha.2).le
  | succ k ih =>
    rcases lt_trichotomy a b with h | h | h
    · rw [term,ite_eq_right (not_le.mpr h)]
      exact ih (by omega) hu ⟨sub_pos.mpr h, (sub_le_self _ ha.1.le).trans_lt hb.2⟩ ha
    · rw [h,term_tie _ _ _ hb.1.le]
    · rw [term,ite_eq_left h.le]
      exact ih (by omega) hv ⟨sub_pos.mpr h, (sub_le_self _ hb.1.le).trans_lt ha.2⟩ hb

theorem G_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hne : x ≠ 1/2) : 0 < G x := by
  have hy : 1-x ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2,by linarith [hx.1]⟩
  apply (summable_summand hx).tsum_pos (fun n => term_nonneg one_pos one_pos hy hx n) 0
  rcases lt_or_gt_of_ne hne with h | h
  · have hb : x < 1-x := by linarith
    rw [summand,term,ite_eq_left hb.le]
    exact mul_pos (w_pos one_pos one_pos) (D_pos hx.1 hb hy.2)
  · have hb : 1-x < x := by linarith
    rw [summand,term,ite_eq_right (not_le.mpr hb)]
    exact mul_pos (w_pos one_pos one_pos) (D_pos hy.1 hb hx.2)

/-- At a rational angle, the series agrees exactly with the stopped finite sum. -/
theorem rational_finite_sum {x : ℝ} {r s : ℕ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (he : x * s = r) :
    ∃ N : ℕ, (∀ k, N ≤ k → summand k x = 0) ∧ G x = ∑ k ∈ Finset.range N, summand k x := by
  obtain ⟨q,N,h₁,h₂,_,h₃⟩ := finite_path hx hs he
  simp only [Pair.start_step] at h₃
  have ht (k : ℕ) : summand (k+N) x = 0 := by
    rw [(h₃ k).eq_of_nhds,Pair.atStep,← h₂,term_tie k _ _ h₁.1.1.le]
  refine ⟨N,?_,?_⟩
  · intro k hk
    simpa only [Nat.sub_add_cancel hk] using ht (k-N)
  · simpa only [G,ht,tsum_zero,add_zero] using
      ((summable_summand hx).sum_add_tsum_nat_add N).symm

theorem continuous_extension_unique {F : ℝ → ℝ} (hf : ContinuousOn F (Ioo (0:ℝ) 1))
    (hr : ∀ q : ℚ, (q:ℝ) ∈ Ioo (0:ℝ) 1 → F q = G q) :
    EqOn F G (Ioo (0:ℝ) 1) := by
  intro x hx
  obtain ⟨u,_,_,hu⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have hf' := (hf.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.comp hu
  have hg' := (continuousOn_G.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.comp hu
  exact tendsto_nhds_unique_of_eventuallyEq hf' hg'
    ((hu.eventually (isOpen_Ioo.mem_nhds hx)).mono (fun n h => hr (u n) h))

end XXZ.Step70.Angles
