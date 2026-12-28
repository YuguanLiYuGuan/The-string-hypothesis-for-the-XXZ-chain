import AnnalsGibbs.ClaudeTBAPrP
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Indicator

/-!
Subsequences and the product of the sample spaces (09_segments.tex:32-45).

(Ω_L, P_L) are the sample spaces, m is a measure on the space X of observation points, and F_i(L,ω) ⊆ X is the set of the points
at which the i-th comparison fails for the sample ω of length L, i ∈ ℕ.  The i-th failure measure is ∫ m(F_i(L,ω)) dP_L(ω).

* `Lim.extract_two_pow`: if every failure measure tends to zero, then from any subsequence one can choose a further one such that
  at step n the first n failure measures sum to at most 2^{-n}.
* `Lim.product_ae`: on the product of the sample spaces along such a subsequence, for almost every sample sequence almost every
  observation point leaves each F_i after finitely many steps.
* `Lim.prob_of_product`: events that occur only finitely often along a further subsequence of every subsequence, for almost
  every sample sequence, have probabilities tending to zero.
* `Lim.conv_prob`: if along a further subsequence of every subsequence, for almost every sample sequence, a random point of a
  compact set has only the limit point ρ, then it converges to ρ in probability.
* `Lim.axis_limits_product`, `Ang.limits_product`: (3.15) along almost every sample sequence, for Δ ≥ 1 and for the easy plane.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim

section Product
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]

/-- **The choice of the subsequence** (09_segments.tex:37-40): if countably many failure measures tend to zero, then every
subsequence φ has a further one φ∘ψ such that at step n the first n failure measures sum to at most 2^{-n}. -/
theorem extract_two_pow {a : ℕ → ∀ L, Ω L → ℝ≥0∞} (ha : ∀ i, Tendsto (fun L => ∫⁻ ω, a i L ω ∂P L) atTop (𝓝 0)) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ n, ∑ i ∈ Finset.range n, ∫⁻ ω, a i (φ (ψ n)) ω ∂P (φ (ψ n)) ≤ 2⁻¹ ^ n := by
  have h1 : ∀ n : ℕ, ∀ᶠ k in atTop, ∑ i ∈ Finset.range n, ∫⁻ ω, a i (φ k) ω ∂P (φ k) ≤ 2⁻¹ ^ n := fun n => by
    have h2 : Tendsto (fun k => ∑ i ∈ Finset.range n, ∫⁻ ω, a i (φ k) ω ∂P (φ k)) atTop (𝓝 (∑ i ∈ Finset.range n, 0)) :=
      tendsto_finsetSum _ fun i _ => (ha i).comp hφ.tendsto_atTop
    rw [Finset.sum_const_zero] at h2
    exact (ENNReal.tendsto_nhds_zero.1 h2) _ (ENNReal.pow_pos (by simp) n)
  exact extraction_forall_of_eventually h1

/-- **Borel–Cantelli and Fubini on the product of the sample spaces** (09_segments.tex:40-42): if at step n the first n failure
measures sum to at most 2^{-n}, then for almost every sample sequence ω, at almost every observation point x and for every i, the
i-th comparison at x fails only for finitely many members of the sequence.  Premise on the sets: ω ↦ m(F_i(L,ω)) is measurable,
which is automatic for discrete sample spaces. -/
theorem product_ae {X : Type*} [MeasurableSpace X] {m : Measure X} {F : ℕ → ∀ L, Ω L → Set X}
    (hF : ∀ i L, Measurable fun ω => m (F i L ω)) {ψ : ℕ → ℕ}
    (h : ∀ n, ∑ i ∈ Finset.range n, ∫⁻ ω, m (F i (ψ n) ω) ∂P (ψ n) ≤ 2⁻¹ ^ n) :
    ∀ᵐ ω ∂Measure.infinitePi fun k => P (ψ k), ∀ᵐ x ∂m, ∀ i, ∀ᶠ k in atTop, x ∉ F i (ψ k) (ω k) := by
  set ℙ := Measure.infinitePi fun k => P (ψ k) with hℙ
  have h1 : ∀ i, ∀ᵐ ω ∂ℙ, ∑' k, m (F i (ψ (k + (i+1))) (ω (k + (i+1)))) < ⊤ := fun i => by
    have mk : ∀ k, Measurable fun ω : ∀ k, Ω (ψ k) => m (F i (ψ k) (ω k)) := fun k => (hF i (ψ k)).comp (measurable_pi_apply k)
    refine ae_lt_top (Measurable.tsum fun k => mk _) ?_
    rw [lintegral_tsum fun k => (mk _).aemeasurable]
    have h2 : ∀ k, ∫⁻ ω, m (F i (ψ (k + (i+1))) (ω (k + (i+1)))) ∂ℙ ≤ 2⁻¹ ^ k := fun k => by
      rw [(measurePreserving_eval_infinitePi (fun k => P (ψ k)) (k + (i+1))).lintegral_comp (hF i (ψ (k + (i+1))))]
      refine (Finset.single_le_sum (f := fun j => ∫⁻ ω, m (F j (ψ (k + (i+1))) ω) ∂P (ψ (k + (i+1)))) (fun _ _ => zero_le)
        (Finset.mem_range.2 (show i < k + (i+1) by omega))).trans ((h (k + (i+1))).trans ?_)
      exact pow_le_pow_right_of_le_one' (by simp) (by omega)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h2)
    rw [ENNReal.tsum_geometric]
    simp
  filter_upwards [ae_all_iff.2 h1] with ω hω
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [ae_eventually_notMem (hω i).ne] with x hx
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hx
  filter_upwards [eventually_ge_atTop (k₀ + (i+1))] with k hk
  have h3 := hk₀ (k - (i+1)) (by omega)
  rwa [show k - (i+1) + (i+1) = k by omega] at h3

/-- **From almost every sample sequence to probability** (09_segments.tex:42-45): measurable events B_L have probabilities tending
to zero if every subsequence has a further one along which, for almost every sample sequence, only finitely many of them occur. -/
theorem prob_of_product {B : ∀ L, Set (Ω L)} (hB : ∀ L, MeasurableSet (B L))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ k)), ∀ᶠ k in atTop, ω k ∉ B (φ (ψ k))) :
    Tendsto (fun L => P L (B L)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ₀, h0, h1⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, -, h2⟩ := h (ns ∘ φ₀) h1
  refine ⟨φ₀ ∘ ψ, ?_⟩
  set ℙ := Measure.infinitePi fun k => P ((ns ∘ φ₀) (ψ k)) with hℙ
  have h3 : ∀ k, P (ns ((φ₀ ∘ ψ) k)) (B (ns ((φ₀ ∘ ψ) k))) = ℙ {ω | ω k ∈ B ((ns ∘ φ₀) (ψ k))} := fun k =>
    ((measurePreserving_eval_infinitePi (fun k => P ((ns ∘ φ₀) (ψ k))) k).measure_preimage (hB _).nullMeasurableSet).symm
  simp only [h3]
  have h4 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := ℙ) atTop MeasurableSet.empty
    (As := fun k => {ω : ∀ k, Ω ((ns ∘ φ₀) (ψ k)) | ω k ∈ B ((ns ∘ φ₀) (ψ k))}) (fun k => measurable_pi_apply k (hB _))
    (h2.mono fun ω hω => hω.mono fun k hk => ⟨fun h => absurd h hk, fun h => absurd h (notMem_empty ω)⟩)
  rwa [measure_empty] at h4

/-- **Uniqueness of the limit gives convergence in probability** (09_segments.tex:42-45), for random points f_L(ω) of a compact
set K: if every subsequence has a further one along which, for almost every sample sequence, ρ is the only limit point of
f_{L_k}(ω_k), then P_L(f_L ∉ U) → 0 for every neighbourhood U of ρ for which the events {f_L ∉ U} are measurable.  For the
measures μ_L of bounded mass on the compactification: `weak_prob`. -/
theorem conv_prob {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {f : ∀ L, Ω L → Y} (hf : ∀ L ω, f L ω ∈ K)
    {ρ : Y} {U : Set Y} (hU : U ∈ 𝓝 ρ) (hm : ∀ L, MeasurableSet {ω | f L ω ∉ U})
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ k)),
      ∀ y ∈ K, MapClusterPt y atTop (fun k => f (φ (ψ k)) (ω k)) → y = ρ) :
    Tendsto (fun L => P L {ω | f L ω ∉ U}) atTop (𝓝 0) :=
  prob_of_product P hm fun φ hφ => by
    obtain ⟨ψ, hψ, h1⟩ := h φ hφ
    exact ⟨ψ, hψ, h1.mono fun ω hω => ((hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun k => hf _ _)
      hω).eventually hU).mono fun k hk h2 => h2 hk⟩

end Product

section Axis
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ}
  (h : Axis.Heights M Γ) {mX : Measure ℝ} [SFinite mX] [IsFiniteMeasureOnCompacts (mX.prod (volume : Measure ℝ))] {pr : ℝ → X}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- If a point of the strip leaves every failure set of (3.15) with the boxes K_n and the tolerances 1/(n+1), the limit (3.15)
holds there. -/
theorem axis_lim_of_fail {I : ℕ → X → ℝ → ℝ} {N : ℕ → ℝ} {F : ℕ → ℕ → ℕ → ℂ → ℂ} {i j : ℕ} {p : ℝ × ℝ} (hy : |p.2| < h.t)
    (hp : ∀ n : ℕ, ∀ᶠ k in atTop, p ∉ Fail h I pr (N k) (F k) i j (Kbox h.t n) (1/((n:ℝ)+1))) :
    (∀ᶠ k in atTop, F k i j (wL (p.1, p.2 - (i+j)*h.t)) ≠ 0) ∧
      Tendsto (fun k => Seg.lg (N k) (F k i j (wL (p.1, p.2 - (i+j)*h.t)))) atTop
        (𝓝 (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2)) := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, F k i j (wL (p.1, p.2 - (i+j)*h.t)) ≠ 0 ∧
      |Seg.lg (N k) (F k i j (wL (p.1, p.2 - (i+j)*h.t))) - (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2)| < ε :=
    fun ε hε => by
      obtain ⟨n, h1, h2⟩ := ((Kbox_mem h.t_pos hy).and
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))).exists
      filter_upwards [hp n] with k hk
      by_contra h3
      exact hk ⟨h1, fun h4 => h3 ⟨h4.1, h4.2.trans h2⟩⟩
  refine ⟨(key 1 one_pos).mono fun k hk => hk.1, ?_⟩
  rw [Metric.tendsto_nhds]
  exact fun ε hε => (key ε hε).mono fun k hk => by rw [Real.dist_eq]; exact hk.2

/-- **(3.15) along almost every sample sequence** (09_segments.tex:32-33, 37-42), Δ ≥ 1: under (3.15) in measure every subsequence
has a further one such that, for almost every sequence of samples in the product of the sample spaces, at almost every observation
point x + iy with |y| < t and for all i < j, (rL)⁻¹ log|F_ij| → 𝓗(x, y+(i-j)t) + I_{j-i}(x,y). -/
theorem axis_limits_product {I : ℕ → X → ℝ → ℝ} {N : ℕ → ℝ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : LimitAB h P I pr mX N F)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ k)), ∀ᵐ p ∂(mX.prod volume), ∀ i j : ℕ, i < j → |p.2| < h.t →
        (∀ᶠ k in atTop, F (φ (ψ k)) (ω k) i j (wL (p.1, p.2 - (i+j)*h.t)) ≠ 0) ∧
        Tendsto (fun k => Seg.lg (N (φ (ψ k))) (F (φ (ψ k)) (ω k) i j (wL (p.1, p.2 - (i+j)*h.t)))) atTop
          (𝓝 (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2)) := by
  classical
  -- the enumeration of the segments, the compact boxes and the tolerances
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  let S : ℕ → ∀ L, Ω L → Set (ℝ × ℝ) := fun i L ω => if (g i).1 < (g i).2.1 then
    Fail h I pr (N L) (F L ω) (g i).1 (g i).2.1 (Kbox h.t (g i).2.2) (1/(((g i).2.2:ℝ)+1)) else ∅
  have h1 : ∀ i, Tendsto (fun L => ∫⁻ ω, (mX.prod volume) (S i L ω) ∂P L) atTop (𝓝 0) := fun i => by
    by_cases hr : (g i).1 < (g i).2.1
    · simp only [S, ite_eq_left hr]
      exact hF _ _ hr _ (Kbox_compact _ _) (fun p hp => Kbox_lt h.t_pos hp) _ (by positivity)
    · simp only [S, ite_eq_right hr, measure_empty, lintegral_zero]
      exact tendsto_const_nhds
  obtain ⟨ψ, hψ, h2⟩ := extract_two_pow P h1 hφ
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [product_ae P (F := S) (ψ := fun k => φ (ψ k)) (fun i L => Measurable.of_discrete) h2] with ω hω
  filter_upwards [hω] with p hp i j hij hy
  refine axis_lim_of_fail h (N := fun k => N (φ (ψ k))) (F := fun k => F (φ (ψ k)) (ω k)) hy fun n => ?_
  obtain ⟨a, ha⟩ := hg (i, j, n)
  have h3 := hp a
  simp only [S, ha, ite_eq_left hij] at h3
  exact h3

end Axis
end XXZ.AnnalsGibbs.TBA.Lim

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

section Product
variable {α : ℝ} {Λ : ℕ∞} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)]
  (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]

/-- If a point of the strip leaves every failure set of (3.15) with the boxes K_n and the tolerances 1/(n+1), the limits (3.15)
hold there. -/
theorem lim_of_fail {I : ℕ → ℝ → ℝ → ℝ} {N : ℕ → ℝ} {F : ℕ → ℕ → ℕ → ℂ → ℂ} {r : ℕ} (hc : 0 < π * (row α r).c) {p : ℝ × ℝ}
    (hy : |p.2| < π * (row α r).c)
    (h : ∀ n : ℕ, ∀ᶠ k in atTop, p ∉ FailP α I (N k) (F k) r (Kbox (π * (row α r).c) n) (1/((n:ℝ)+1))) :
    ((∀ᶠ k in atTop, F k 0 ((row α r).u + (row α r).v) (wP α r p) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (F k 0 ((row α r).u + (row α r).v) (wP α r p))) atTop (𝓝 (edgeH α 0 (wP α r p) + I r p.1 p.2))) ∧
    ((∀ᶠ k in atTop, F k 1 ((row α r).u + (row α r).v + 1) (wP α r p) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (F k 1 ((row α r).u + (row α r).v + 1) (wP α r p))) atTop
        (𝓝 (edgeH α ((row α r).u + (row α r).v) (wP α r p) - I r p.1 p.2))) := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (F k 0 ((row α r).u + (row α r).v) (wP α r p) ≠ 0 ∧
        |lg (N k) (F k 0 ((row α r).u + (row α r).v) (wP α r p)) - (edgeH α 0 (wP α r p) + I r p.1 p.2)| < ε) ∧
      (F k 1 ((row α r).u + (row α r).v + 1) (wP α r p) ≠ 0 ∧
        |lg (N k) (F k 1 ((row α r).u + (row α r).v + 1) (wP α r p)) -
          (edgeH α ((row α r).u + (row α r).v) (wP α r p) - I r p.1 p.2)| < ε) := fun ε hε => by
    obtain ⟨n, h1, h2⟩ := ((Kbox_mem hc hy).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))).exists
    filter_upwards [h n] with k hk
    by_contra h3
    refine hk ⟨h1, fun h4 => h3 ?_⟩
    exact ⟨⟨h4.1.1, h4.1.2.trans h2⟩, h4.2.1, h4.2.2.trans h2⟩
  refine ⟨⟨(key 1 one_pos).mono fun k hk => hk.1.1, ?_⟩, (key 1 one_pos).mono fun k hk => hk.2.1, ?_⟩
  · rw [Metric.tendsto_nhds]
    exact fun ε hε => (key ε hε).mono fun k hk => by rw [Real.dist_eq]; exact hk.1.2
  · rw [Metric.tendsto_nhds]
    exact fun ε hε => (key ε hε).mono fun k hk => by rw [Real.dist_eq]; exact hk.2.2

/-- **(3.15) along almost every sample sequence** (09_segments.tex:32-33, 37-42), for the easy plane: under (3.15) in measure
every subsequence has a further one such that, for almost every sequence of samples in the product of the sample spaces, at almost
every observation point x + iy and in every row r of the table with |y| < πc_r, (rL)⁻¹ log|A| → H_0 + I_{D_r}(x,y) and
(rL)⁻¹ log|B| → H_D - I_{D_r}(x,y). -/
theorem limits_product (hL : IsLen α Λ) {I : ℕ → ℝ → ℝ → ℝ} {N : ℕ → ℝ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : LimitABp Λ α I P N F) {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ k)), ∀ᵐ p : ℝ × ℝ, ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → |p.2| < π * (row α r).c →
        ((∀ᶠ k in atTop, F (φ (ψ k)) (ω k) 0 ((row α r).u + (row α r).v) (wP α r p) ≠ 0) ∧
          Tendsto (fun k => lg (N (φ (ψ k))) (F (φ (ψ k)) (ω k) 0 ((row α r).u + (row α r).v) (wP α r p))) atTop
            (𝓝 (edgeH α 0 (wP α r p) + I r p.1 p.2))) ∧
        ((∀ᶠ k in atTop, F (φ (ψ k)) (ω k) 1 ((row α r).u + (row α r).v + 1) (wP α r p) ≠ 0) ∧
          Tendsto (fun k => lg (N (φ (ψ k))) (F (φ (ψ k)) (ω k) 1 ((row α r).u + (row α r).v + 1) (wP α r p))) atTop
            (𝓝 (edgeH α ((row α r).u + (row α r).v) (wP α r p) - I r p.1 p.2))) := by
  classical
  have hw : ∀ r : ℕ, 1 ≤ r ∧ (r:ℕ∞) ≤ Λ → 0 < π * (row α r).c := fun r hr => mul_pos Real.pi_pos (hL.c_pos hr.1 hr.2)
  -- the enumeration of the rows, the compact boxes and the tolerances
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ × ℕ)
  let S : ℕ → ∀ L, Ω L → Set (ℝ × ℝ) := fun i L ω => if 1 ≤ (g i).1 ∧ ((g i).1:ℕ∞) ≤ Λ then
    FailP α I (N L) (F L ω) (g i).1 (Kbox (π * (row α (g i).1).c) (g i).2) (1/(((g i).2:ℝ)+1)) else ∅
  have h1 : ∀ i, Tendsto (fun L => ∫⁻ ω, volume (S i L ω) ∂P L) atTop (𝓝 0) := fun i => by
    by_cases hr : 1 ≤ (g i).1 ∧ ((g i).1:ℕ∞) ≤ Λ
    · simp only [S, ite_eq_left hr]
      exact hF _ hr.1 hr.2 _ (Kbox_compact _ _) (fun p hp => Kbox_lt (hw _ hr) hp) _ (by positivity)
    · simp only [S, ite_eq_right hr, measure_empty, lintegral_zero]
      exact tendsto_const_nhds
  obtain ⟨ψ, hψ, h2⟩ := extract_two_pow P h1 hφ
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [product_ae P (F := S) (ψ := fun k => φ (ψ k)) (fun i L => Measurable.of_discrete) h2] with ω hω
  filter_upwards [hω] with p hp r hr1 hr2 hy
  refine lim_of_fail (N := fun k => N (φ (ψ k))) (F := fun k => F (φ (ψ k)) (ω k)) (hw r ⟨hr1, hr2⟩) hy fun n => ?_
  obtain ⟨i, hi⟩ := hg (r, n)
  have h3 := hp i
  simp only [S, hi, ite_eq_left (show 1 ≤ r ∧ (r:ℕ∞) ≤ Λ from ⟨hr1, hr2⟩)] at h3
  exact h3

end Product

#print axioms Lim.extract_two_pow
#print axioms Lim.product_ae
#print axioms Lim.prob_of_product
#print axioms Lim.conv_prob
#print axioms Lim.axis_limits_product
#print axioms limits_product

end XXZ.AnnalsGibbs.TBA.Ang
end
