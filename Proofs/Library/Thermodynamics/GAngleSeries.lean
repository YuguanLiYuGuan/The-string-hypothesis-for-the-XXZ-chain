import XXZ.PhaseFourGAngleBound

/-! Step 69 §§3–4. Pass to the infinite series using a summable Lipschitz bound. -/
noncomputable section
open Set Real Filter
open scoped Topology NNReal
namespace XXZ.Step70.Angles

def bound (M : ℝ≥0) (n : ℕ) : ℝ := 2 / ((n:ℝ)+2)^2 * M

theorem bound_nonneg (M : ℝ≥0) (n : ℕ) : 0 ≤ bound M n := by unfold bound; positivity

theorem summable_bound (M : ℝ≥0) : Summable (bound M) := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr
    (show 1 < (2:ℕ) by decide))
  unfold bound
  simpa [div_eq_mul_inv] using (h.mul_left 2).mul_right (M:ℝ)

theorem summand_bound {R x y : ℝ} {M : ℝ≥0} (hR : R < 1)
    (hM : LipschitzOnWith M dH (Icc 0 R)) (hx : x ∈ Icc (1-R) R)
    (hy : y ∈ Icc (1-R) R) (n : ℕ) :
    |summand n x - summand n y| ≤ bound M n * |x-y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge h)
  have hm : Move R 1 1 (1-x) x (1-y) y (y-x) := by
    refine ⟨by decide, by decide, by linarith [hx.1], by linarith [hx.1],
      by linarith [hy.2], hy.2, sub_nonneg.mpr h, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
  simpa only [summand, bound, Nat.cast_one, show (1:ℝ)+1+n = n+2 by ring]
    using hm.term_bound hR hM n

theorem compact_interval {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ R : ℝ, R < 1 ∧ x ∈ Ioo (1-R) R := by
  obtain ⟨R,hR,hR'⟩ := exists_between (max_lt (show 1-x < 1 by linarith [hx.1]) hx.2)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hR
  exact ⟨R,hR',by linarith,h2⟩

theorem summable_summand {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : Summable fun n => summand n x := by
  obtain ⟨R,hR,h1,h2⟩ := compact_interval hx
  obtain ⟨M,hM⟩ := dH_lipschitz hR
  refine ((summable_bound M).mul_right |x - 1/2|).of_norm_bounded fun n => ?_
  have h := summand_bound hR hM ⟨h1.le,h2.le⟩
    (show 1/2 ∈ Icc (1-R) R from ⟨by linarith,by linarith⟩) n
  have e : summand n (1/2) = 0 := by
    unfold summand
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, term_tie _ _ _ (by norm_num)]
  rwa [e,sub_zero,← Real.norm_eq_abs] at h

theorem G_lipschitz {R : ℝ} (hR : R < 1) : ∃ K : ℝ≥0, LipschitzOnWith K G (Icc (1-R) R) := by
  obtain ⟨M,hM⟩ := dH_lipschitz hR
  refine ⟨⟨∑' n, bound M n, tsum_nonneg (bound_nonneg M)⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hi {z : ℝ} (hz : z ∈ Icc (1-R) R) : z ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [hz.1], hz.2.trans_lt hR⟩
  have hs := (summable_summand (hi hx)).sub (summable_summand (hi hy))
  rw [Real.dist_eq, Real.dist_eq, G, G,
    ← (summable_summand (hi hx)).tsum_sub (summable_summand (hi hy)), ← Real.norm_eq_abs]
  change _ ≤ (∑' n, bound M n) * |x-y|
  rw [← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum ?_
    ((summable_bound M).mul_right |x-y|))
  intro n
  rw [Real.norm_eq_abs]
  exact summand_bound hR hM hx hy n

theorem locallyLipschitzOn_G : LocallyLipschitzOn (Ioo (0:ℝ) 1) G := by
  intro x hx
  obtain ⟨R,hR,h1,h2⟩ := compact_interval hx
  obtain ⟨K,hK⟩ := G_lipschitz hR
  exact ⟨K, Icc (1-R) R, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h1 h2), hK⟩

theorem continuousOn_G : ContinuousOn G (Ioo (0:ℝ) 1) := locallyLipschitzOn_G.continuousOn

/-- Dominated convergence on difference quotients, including one-sided quotients. -/
theorem hasDerivWithinAt_G {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) {s : Set ℝ} {g : ℕ → ℝ}
    (hg : ∀ n, HasDerivWithinAt (summand n) (g n) s x) :
    HasDerivWithinAt G (∑' n, g n) s x := by
  obtain ⟨R,hR,h1,h2⟩ := compact_interval hx
  obtain ⟨M,hM⟩ := dH_lipschitz hR
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have he : ∀ᶠ y in 𝓝[s \ {x}] x, y ∈ Icc (1-R) R :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h1 h2)
  have ht : Tendsto (fun y => ∑' n, slope (summand n) x y) (𝓝[s \ {x}] x) (𝓝 (∑' n, g n)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun y n => slope (summand n) x y)
      (summable_bound M) (fun n => (hasDerivWithinAt_iff_tendsto_slope.mp (hg n))) ?_
    filter_upwards [he, self_mem_nhdsWithin] with y hy hne n
    have hn : y ≠ x := hne.2
    rw [slope_def_field, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))]
    exact summand_bound hR hM hy ⟨h1.le,h2.le⟩ n
  apply ht.congr'
  filter_upwards [he] with y hy
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hy.1], hy.2.trans_lt hR⟩
  simp only [slope_def_field, tsum_div_const, (summable_summand hy').tsum_sub (summable_summand hx), G]

theorem hasDerivAt_G {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) {g : ℕ → ℝ}
    (hg : ∀ n, HasDerivAt (summand n) (g n) x) : HasDerivAt G (∑' n, g n) x := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_G hx fun n => (hg n).hasDerivWithinAt

end XXZ.Step70.Angles
