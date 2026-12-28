import XXZ.PhaseFourLpResult
/-! Step 70 (1) and the last paragraph. Accumulation points, as opposed
to all members, of the compact set have to be irrational. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace XXZ.Step70
open Angles

/-- The fixed angle assertion used from step 69. -/
def FixedRational : Prop := ∀ a : ℚ, (a:ℝ) ∈ Ioo (0:ℝ) 1 →
  Tendsto (fun n => Gfinite n a) atTop (𝓝 (G a))

/-- The moving-angle limit at an irrational angle. This also quantifies
over subsequences, to agree with the subsequence argument of §2.3. -/
def MovingIrrational : Prop := ∀ a ∈ Ioo (0:ℝ) 1, Irrational a →
  ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 a) →
  Tendsto (fun n => Gfinite (j n) (u n)) atTop (𝓝 (G a))

theorem all_fixed (hf : FixedRational) (hm : MovingIrrational) : ThermalLimit G := by
  intro a ha
  by_cases h : Irrational a
  · exact hm a ha h id tendsto_id _ tendsto_const_nhds
  obtain ⟨r,rfl⟩ := not_not.mp (show ¬(a ∉ Set.range (fun q : ℚ => (q:ℝ))) from h)
  exact hf _ ha

theorem Lp_of_irrational (hm : MovingIrrational) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) := by
  refine Lp_of_ae ?_ hp ht
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (countable_range (fun q : ℚ => (q:ℝ))).ae_notMem angles] with a ha hi
  exact hm a ha hi id tendsto_id _ tendsto_const_nhds

theorem approximation_of_irrational (hm : MovingIrrational) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => |Gfinite n a-Gfinite n (u n)|) atTop (𝓝 0) := by
  simpa using ((hm a ha hi id tendsto_id (fun _ => a) tendsto_const_nhds).sub
    (hm a ha hi id tendsto_id u hu)).abs

theorem compact_uniform (hf : FixedRational) (hm : MovingIrrational)
    {s : Set ℝ} (hc : IsCompact s) (hs : s ⊆ Ioo (0:ℝ) 1)
    (hi : ∀ x ∈ s, AccPt x (𝓟 s) → Irrational x) :
    TendstoUniformlyOn Gfinite G atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  have hb (i : ℕ) : ∃ k, i ≤ k ∧ ∃ a ∈ s, ε ≤ dist (G a) (Gfinite k a) := by
    by_contra! h
    exact hn (eventually_atTop.mpr ⟨i,h⟩)
  choose j hj x hx hv using hb
  obtain ⟨a,ha,φ,hφ,ht⟩ := hc.tendsto_subseq hx
  have hk := (show Tendsto j atTop atTop from tendsto_atTop_mono hj tendsto_id).comp hφ.tendsto_atTop
  have hg := (continuousOn_G a (hs ha)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun i => hs (hx (φ i))⟩)
  have hl : Tendsto (fun i => Gfinite (j (φ i)) (x (φ i))) atTop (𝓝 (G a)) := by
    by_cases hir : Irrational a
    · exact hm _ (hs ha) hir _ hk _ ht
    have hne := mt (hi a ha) hir
    rw [accPt_iff_frequently,not_frequently] at hne
    refine ((all_fixed hf hm a (hs ha)).comp hk).congr' ?_
    filter_upwards [ht.eventually hne] with i hu
    have he : x (φ i) = a := Classical.byContradiction fun h => hu ⟨h,hx _⟩
    simp [he]
  obtain ⟨i,h⟩ := ((hg.dist hl).eventually (gt_mem_nhds (show dist (G a) (G a) < ε by simpa using hε))).exists
  exact (hv (φ i)).not_gt h

end XXZ.Step70
