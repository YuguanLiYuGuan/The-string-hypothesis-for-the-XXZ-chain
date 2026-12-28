import XXZ.PhaseFourGAngleDetSubsequence

/-! Step 70, step70_det.md §§2,3,6. Choose one finite prefix and one
compact interval before passing to large chain sizes. The tail in the
prefix is exact and the two spatial tails are uniform over the rows. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace XXZ.Step70.Angles

variable {α l M C : ℝ}

def targetRow (α l M : ℝ) (j : ℕ) :=
  ∫ x in Icc l M, (ordinaryRow α j).density x

def targetMass (α : ℝ) (k : ℕ) (l M : ℝ) :=
  ∑ j ∈ Finset.range k, (ordinaryRow α j).len * targetRow α l M j

private theorem split_positive {f : ℝ → ℝ} (hf : Integrable f) {a b : ℝ} (h : a ≤ b) :
    (∫ x in Ioi a, f x) = (∫ x in Ioc a b, f x) + ∫ x in Ioi b, f x := by
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf.integrableOn hf.integrableOn,
    Ioc_union_Ioi_eq_Ioi h]

theorem DetRow.Bounded.restrict_loss {r : DetRow} (h : r.Bounded C) (hc : 0 ≤ C)
    (hl : 0 ≤ l) (hm : l ≤ M) :
    0 ≤ r.positive.real univ - (∫ x in Icc l M, r.density x) ∧
    r.positive.real univ - (∫ x in Icc l M, r.density x) ≤ C*r.mass*(l + exp (-M)) := by
  have h0 := h.mass_nonneg
  have hu : (∫ x in Ioc 0 l, r.density x) ≤ C*r.mass*l := by
    have hi : (∫ x in Ioc 0 l, r.density x) ≤ ∫ _ : ℝ in Ioc 0 l, C*r.mass := by
      refine integral_mono h.integrable.restrict (integrable_const _) fun x => ?_
      exact (le_abs_self _).trans ((h.estimate x).trans
        (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))))
    refine hi.trans_eq ?_
    rw [← intervalIntegral.integral_of_le hl,intervalIntegral.integral_const,smul_eq_mul,
      sub_zero,mul_comm]
  have hv : (∫ x in Ioi M, r.density x) ≤ C*r.mass*exp (-M) := by
    rw [← integral_exp_neg_Ioi,← integral_const_mul]
    refine integral_mono_ae h.integrable.restrict ((integrableOn_exp_neg_Ioi M).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp := (hl.trans hm).trans (show M < x from hx).le
    simpa only [abs_of_nonneg hp] using (le_abs_self _).trans (h.estimate x)
  rw [measureReal_def,h.positive_univ,ENNReal.toReal_ofReal (integral_nonneg h.nonnegative),
    integral_Icc_eq_integral_Ioc,positiveAxis,split_positive h.integrable hl,
    split_positive h.integrable hm]
  have h1 : 0 ≤ ∫ x in Ioc 0 l, r.density x := integral_nonneg h.nonnegative
  have h2 : 0 ≤ ∫ x in Ioi M, r.density x := integral_nonneg h.nonnegative
  constructor <;> linarith

theorem targetMass_bounds (hα : α ∈ Ioo (0:ℝ) 1) (hc : 0 ≤ C)
    (h : ∀ j, (ordinaryRow α j).Bounded C) (k : ℕ) (hl : 0 ≤ l) (hm : l ≤ M) :
    (state α k).remainder / 2 ≤ 1 - targetMass α k l M ∧
    1 - targetMass α k l M ≤ (state α k).remainder / 2 + 2*C*(l + exp (-M)) := by
  let loss := fun j => rowMass α j / 2 - (ordinaryRow α j).len * targetRow α l M j
  have he (j : ℕ) : loss j = (ordinaryRow α j).len *
      ((ordinaryRow α j).positive.real univ - ∫ x in Icc l M, (ordinaryRow α j).density x) := by
    rw [mul_sub,ordinary_positive_weight hα]
    rfl
  have h0 (j : ℕ) : 0 ≤ loss j := by
    rw [he]
    exact mul_nonneg (Nat.cast_nonneg _) ((h j).restrict_loss hc hl hm).1
  have h1 (j : ℕ) : loss j ≤ rowMass α j * (C*(l+exp (-M))) := by
    rw [he,← ordinaryRow_weight,DetRow.weight]
    exact (mul_le_mul_of_nonneg_left ((h j).restrict_loss hc hl hm).2
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have heq : (∑ j ∈ Finset.range k, loss j) =
      (2 - (state α k).remainder)/2 - targetMass α k l M := by
    simp only [loss,targetMass,Finset.sum_sub_distrib,← Finset.sum_div,mass_used hα]
  have hu := Finset.sum_nonneg (s:=Finset.range k) fun j _ => h0 j
  have hv := Finset.sum_le_sum (s:=Finset.range k) fun j _ => h1 j
  rw [heq] at hu
  rw [heq,← Finset.sum_mul,mass_used hα] at hv
  have hr : 0 ≤ (state α k).remainder := by unfold Pair.remainder remainingMass; positivity
  have hx : 0 ≤ (state α k).remainder * (C*(l+exp (-M))) := by positivity
  constructor <;> linarith

theorem targetMass_tendsto (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) :
    Tendsto (fun k : ℕ => targetMass α k (1/(k:ℝ)) k) atTop (𝓝 1) := by
  obtain ⟨r,hr,h1,h2⟩ := compact_interval hα
  have h0 : r ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hr⟩
  have h := ordinaryRow_bounded hα h0 (by linarith) h2.le
  have ht := (remainder_zero_limit hi).div_const 2
  have hl : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun k : ℕ => exp (-(k:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun k : ℕ => (state α k).remainder/2 +
      2*densityBound r*(1/(k:ℝ)+exp (-(k:ℝ)))) atTop (𝓝 0) := by
    simpa only [zero_div,add_zero,mul_zero] using ht.add ((hl.add hm).const_mul (2*densityBound r))
  have hv : Tendsto (fun k : ℕ => 1-targetMass α k (1/(k:ℝ)) k) atTop (𝓝 0) := by
    rw [zero_div] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hb := targetMass_bounds hα (densityBound_pos h0).le h k
        (by positivity : (0:ℝ) ≤ 1/(k:ℝ)) ((div_le_self zero_le_one hp).trans hp)
    · exact hb.1
    · exact hb.2
  simpa only [sub_zero,sub_sub_cancel] using hv.const_sub 1

theorem targetMass_exists (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (l M : ℝ), 0 < k ∧ 0 < l ∧ l < M ∧ 1-ε < targetMass α k l M := by
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (1:ℕ)).and
    ((targetMass_tendsto hα hi).eventually (lt_mem_nhds (show 1-ε < 1 by linarith)))).exists
  have hp : (1:ℝ) < k := by exact_mod_cast hk
  exact ⟨k,1/(k:ℝ),k,by omega,by positivity,(div_le_self zero_le_one hp.le).trans_lt hp,he⟩

end XXZ.Step70.Angles
