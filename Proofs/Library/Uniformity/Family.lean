import InsRank

/-! Proposition 3.2(iv). Uniformity of the partition denominators as Δ varies.
The proof of the all-length bound below reuses the private lemma of InsRank,
with its full length-zero estimate. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion.Review
open Filter Gibbs Gibbs.Bond Gibbs.Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem all_lengths {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    [Nonempty ι] {V : ι → Transfer H}
    (h : Family V) (hf : ∀ w, ∀ n : ℕ, factor (V w) n ≠ 0) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ w, Estimates (V w) C γ := by
  let : Nontrivial H := ⟨⟨rightEnd,0,rightEnd_ne⟩⟩
  obtain ⟨B,γ,hB,hg,ha⟩ := h.approximation
  obtain ⟨D,hD⟩ := h.bounds hB hg ha (fun n _ w => hf w n)
  let A := Ring.inverse (h.scalar 0)
  let C := max D ‖A‖
  have hl : D ≤ C := le_max_left ..
  obtain ⟨u⟩ := ‹Nonempty ι›
  refine ⟨C,γ,(hD u).one.trans hl,hg,fun w => ?_⟩
  have hw := hD w
  refine ⟨⟨hg,hw.rank,fun n => (hw.gap n).trans
    (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le),hw.leading⟩,
    hw.one.trans hl, hw.left.trans hl, hw.right.trans hl, hw.projection.trans hl,
    fun n => (hw.powers n).trans hl,?_,hw.limit.trans hl⟩
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · have he : A w = (factor (V w) 0)⁻¹ :=
      inverse_apply (f:=h.scalar 0) (fun s => hf s 0) w
    rw [← he]
    exact (A.norm_coe_le_norm w).trans (le_max_right ..)
  · exact (hw.normal n hn).trans hl


private theorem valid_near {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    [Nonempty ι] {V : ι → Transfer H} (h : Family V) (x : ι)
    (hn : ∀ n, factor (V x) n ≠ 0) :
    ∀ᶠ w in 𝓝 x, ∀ n, factor (V w) n ≠ 0 := by
  let : Nontrivial H := ⟨⟨rightEnd,0,rightEnd_ne⟩⟩
  obtain ⟨B,γ,hB,hg,ha⟩ := h.approximation
  have hu : IsUnit h.bulk := h.bulk.isUnit_iff_forall_ne_zero.mpr (fun t => (h.gap t).nonzero)
  have hu' : ∀ᶠ n in atTop, IsUnit (h.scalar n) :=
    (h.uniform_limit hB hg ha).eventually (Units.isOpen.mem_nhds hu)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu'
  have hs : ∀ᶠ w in 𝓝 x, ∀ n ∈ Finset.range N, factor (V w) n ≠ 0 :=
    (eventually_all_finset _).mpr fun n _ =>
      (h.scalar n).continuous.continuousAt.eventually_ne (hn n)
  filter_upwards [hs] with w hw n
  rcases lt_or_ge n N with hlt|hle
  · exact hw n (Finset.mem_range.mpr hlt)
  · exact (h.scalar n).isUnit_iff_forall_ne_zero.mp (hN n hle) w

theorem around {X : Type} [MetricSpace X] [ProperSpace X] (V : X → Transfer H) (x : X)
    (hv : ∀ᶠ w in 𝓝 x, ContinuousAt (fun q => (V q).T) w ∧
      ContinuousAt (fun q => (V q).P) w ∧ ContinuousAt (fun q => (V q).left) w ∧
      ContinuousAt (fun q => (V q).right) w ∧ Gap (V w))
    (hn : ∀ n, factor (V x) n ≠ 0) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧
      ∀ᶠ w in 𝓝 x, Estimates (V w) C γ ∧ ∀ n, factor (V w) n ≠ 0 := by
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  have fam (r : ℝ) (hr : r ≤ ε) :
      Family (fun w : Metric.closedBall x r => V w) := by
    have aux (w : Metric.closedBall x r) := he (Metric.closedBall_subset_closedBall hr w.property)
    refine ⟨?_,?_,?_,?_,fun w => (aux w).2.2.2.2⟩
    · exact continuous_iff_continuousAt.mpr fun w =>
        (aux w).1.comp continuous_subtype_val.continuousAt
    · exact continuous_iff_continuousAt.mpr fun w =>
        (aux w).2.1.comp continuous_subtype_val.continuousAt
    · exact continuous_iff_continuousAt.mpr fun w =>
        (aux w).2.2.1.comp continuous_subtype_val.continuousAt
    · exact continuous_iff_continuousAt.mpr fun w =>
        (aux w).2.2.2.1.comp continuous_subtype_val.continuousAt
  let K := Metric.closedBall x ε
  let x₀ : K := ⟨x,Metric.mem_closedBall_self hε.le⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ ε)
  let : Nonempty K := ⟨x₀⟩
  have hlo : ∀ᶠ w in 𝓝 x, ∀ n, factor (V w) n ≠ 0 := by
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (valid_near (fam ε le_rfl) x₀ hn)
    filter_upwards [Metric.closedBall_mem_nhds x hε,Metric.ball_mem_nhds x hδ] with w hw ha
    exact hd (y := (⟨w,hw⟩ : K)) ha
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlo
  let r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  let : CompactSpace (Metric.closedBall x r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ r)
  let : Nonempty (Metric.closedBall x r) := ⟨⟨x,Metric.mem_closedBall_self hr.le⟩⟩
  obtain ⟨C,γ,hC,hg,hh⟩ := all_lengths (fam r (min_le_right ..))
    (fun w => hd (Metric.closedBall_subset_closedBall (min_le_left ..) w.property))
  refine ⟨C,γ,hC,hg,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x hr,hlo] with w hw ha
  exact ⟨hh ⟨w,hw⟩,ha⟩

#print axioms around
end XXZ.AnnalsGibbs.Original.Insertion.Review
