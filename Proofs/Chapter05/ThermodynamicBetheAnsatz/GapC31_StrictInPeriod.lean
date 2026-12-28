import AnnalsGibbs.ClaudeTBAGapC26
import AnnalsGibbs.ClaudeTBAGapC27

/-!
The count of exceptional segments and sample sequences, continued (09_segments.tex:32-33, 44-45, 71-75, 146-148, 157-167).

* `Lim.weak_prob`: measures of bounded mass on the sphere converge weakly in probability, if along a further subsequence of every
  subsequence, for almost every sequence of samples, the limit is the only limit point.
* `Ang.avg_le`: the bound limsup_L ∫ χ_L ≤ 1/n for the normalized area.
* `Ang.excS_prob`, `Ang.mean_count`: the exceptional segments of any length D in the mean E_M over the samples, for irrational α,
  0 < α ≤ 1/2: ∫ E_M χ_L → 0, and Σ_{l<m} E_M χ_L(x, s+2la) ≤ 1 + ε outside a set of vanishing area.
* `Ang.diff_count`: (5.3) in measure from the count of exceptional segments.
* `Ang.strict_in_period`: at a rational angle every strict segment lies in one of the periods that start at the edge closest to π.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad

/-! ### Weak convergence in probability -/

/-- The measures of mass at most C on the sphere form a compact set. -/
theorem mass_compact (C : NNReal) : IsCompact {m : FiniteMeasure (OnePoint ℂ) | m.mass ≤ C} := by
  have h1 : IsCompact ((fun q : NNReal × ProbabilityMeasure (OnePoint ℂ) => q.1 • q.2.toFiniteMeasure) '' (Icc 0 C ×ˢ univ)) :=
    (isCompact_Icc.prod isCompact_univ).image
      (continuous_fst.smul (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd))
  convert h1 using 1
  ext m
  constructor
  · intro h
    exact ⟨(m.mass, m.normalize), ⟨⟨zero_le, h⟩, mem_univ _⟩, (FiniteMeasure.self_eq_mass_smul_normalize m).symm⟩
  · rintro ⟨⟨c, q⟩, ⟨⟨-, h⟩, -⟩, rfl⟩
    change (c • q.toFiniteMeasure) univ ≤ C
    rw [FunLike.coe_smul]
    simpa using h

/-- **Weak convergence in probability of the measures μ_L** (09_segments.tex:42-45): let the random measures m_L(ω) on the sphere
have mass at most C.  If every subsequence has a further one along which, for almost every sequence of samples in the product of
the sample spaces, ρ is the only weak limit point, then ∫f dm_L → ∫f dρ in probability for every continuous f. -/
theorem weak_prob {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {m : ∀ L, Ω L → FiniteMeasure (OnePoint ℂ)} {C : NNReal} (hm : ∀ L ω, (m L ω).mass ≤ C)
    {ρ : FiniteMeasure (OnePoint ℂ)}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ k)),
      ∀ y, MapClusterPt y atTop (fun k => m (φ (ψ k)) (ω k)) → y = ρ) (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |∫ x, f x ∂(m L ω : Measure (OnePoint ℂ)) - ∫ x, f x ∂(ρ : Measure (OnePoint ℂ))|})
      atTop (𝓝 0) := by
  have hc : Tendsto (fun y : FiniteMeasure (OnePoint ℂ) => ∫ x, f x ∂(y : Measure (OnePoint ℂ))) (𝓝 ρ)
      (𝓝 (∫ x, f x ∂(ρ : Measure (OnePoint ℂ)))) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id (BoundedContinuousFunction.mkOfCompact f)
  have hU : {y : FiniteMeasure (OnePoint ℂ) | |∫ x, f x ∂(y : Measure (OnePoint ℂ)) - ∫ x, f x ∂(ρ : Measure (OnePoint ℂ))| < ε} ∈
      𝓝 ρ := by
    have h1 := hc.eventually (Metric.ball_mem_nhds _ hε)
    exact h1.mono fun y hy => by rwa [Real.dist_eq] at hy
  have h2 := conv_prob P (mass_compact C) (f := m) hm hU (fun L => MeasurableSet.of_discrete) fun φ hφ => by
    obtain ⟨ψ, hψ, h3⟩ := h φ hφ
    exact ⟨ψ, hψ, h3.mono fun ω hω y _ => hω y⟩
  refine h2.congr fun L => congrArg _ ?_
  ext ω
  simp only [mem_ofPred_eq, not_lt]

end XXZ.AnnalsGibbs.TBA.Lim

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg
open scoped LogQuad

variable {α : ℝ}

/-! ### The bound 1/n -/

/-- **limsup_L ∫ χ_L ≤ 1/n for the normalized area** (09_segments.tex:164-166): for functions χ_L ≤ 1 with period 2π in s such
that, for one n, limsup_L Σ_{j<n} χ_L(x, s+ja) ≤ 1 almost everywhere, the averages over B times one period satisfy limsup ≤ 1/n,
for a set B of finite positive measure. -/
theorem avg_le {B : Set ℝ} (hB : volume B ≠ ⊤) (hB0 : volume B ≠ 0) {f : ℕ → ℝ × ℝ → ℝ≥0∞} (hm : ∀ L, Measurable (f L))
    (h1 : ∀ L p, f L p ≤ 1) (hper : ∀ L x s, f L (x, s + 2*π) = f L (x, s)) (a t : ℝ) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ᵐ p : ℝ × ℝ, limsup (fun L => ∑ j ∈ Finset.range n, f L (p.1, p.2 + j * a)) atTop ≤ 1) :
    limsup (fun L => (∫⁻ p in B ×ˢ Ioc t (t + 2*π), f L p) / volume (B ×ˢ Ioc t (t + 2*π))) atTop ≤ 1 / n := by
  set C : ℝ≥0∞ := volume (B ×ˢ Ioc t (t + 2*π)) with hC
  have hCe : C = volume B * ENNReal.ofReal (2*π) := by
    rw [hC, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; congr 2; ring
  have hC' : C ≠ ⊤ := by rw [hCe]; exact ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top
  have hC0 : C ≠ 0 := by rw [hCe]; exact mul_ne_zero hB0 (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
  have mj : ∀ L (j : ℕ), Measurable fun p : ℝ × ℝ => f L (p.1, p.2 + j * a) := fun L j => (hm L).comp (by fun_prop)
  have e1 : ∀ L, (n : ℝ≥0∞) * ∫⁻ p in B ×ˢ Ioc t (t + 2*π), f L p =
      ∫⁻ p in B ×ˢ Ioc t (t + 2*π), ∑ j ∈ Finset.range n, f L (p.1, p.2 + j * a) := fun L => by
    rw [lintegral_finsetSum _ fun j _ => mj L j]
    simp only [shift_period (hm L) (hper L) t]
    simp
  have h2 : limsup (fun L => ∫⁻ p in B ×ˢ Ioc t (t + 2*π), ∑ j ∈ Finset.range n, f L (p.1, p.2 + j * a)) atTop ≤ C := by
    refine (limsup_lintegral_le (g := fun _ => (n : ℝ≥0∞)) (fun L => Finset.measurable_sum _ fun j _ => mj L j)
      (fun L => ae_of_all _ fun p => ?_) ?_).trans ?_
    · exact (Finset.sum_le_sum fun j _ => h1 L _).trans (by simp)
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hC'
    · refine (lintegral_mono_ae (ae_restrict_of_ae h)).trans ?_
      rw [lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have h3 : 1 < c * n := by rwa [ENNReal.div_lt_iff (Or.inl hn0) (Or.inl hnt)] at hc
  have hc1 : C < c * n * C := by
    calc C = 1 * C := (one_mul C).symm
      _ < c * n * C := (ENNReal.mul_lt_mul_iff_left hC0 hC').2 h3
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt (h2.trans_lt hc1)] with L hL
  rw [← e1 L] at hL
  rw [ENNReal.div_le_iff hC0 hC']
  have h4 : (n : ℝ≥0∞) * ∫⁻ p in B ×ˢ Ioc t (t + 2*π), f L p < n * (c * C) := by
    calc _ < c * n * C := hL
      _ = n * (c * C) := by ring
  exact (lt_of_mul_lt_mul_left' h4).le

/-! ### The mean over the samples -/

section Prob
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] (hL : IsLen α ⊤) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
  (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ ⊤ → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
  (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ ⊤ → ∀ x, I j x 0 = 0)
  (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ ⊤ → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
  {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
    fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
include hL hI hI0 hId hr hν h315

/-- **∫ E_M χ_L → 0** (09_segments.tex:164-167): for irrational α and every length D, the mean over the samples of the area of the
points (x,s) in a set B of finite measure times one period at which the segment of length D that starts at the height π + s is
strict with |Z - 1| + |W - 1| > e^{-√(rL)} tends to zero, under the premises of `diff_prob`. -/
theorem excS_prob {B : Set ℝ} (hB : MeasurableSet B) (hB' : volume B ≠ ⊤) (D : ℕ) (t : ℝ) :
    Tendsto (fun L => ∫⁻ ω, volume (excS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α D
      (Real.exp (-√((e.r * L : ℕ) : ℝ))) ∩ B ×ˢ Ioc t (t + 2*π)) ∂P L) atTop (𝓝 0) := by
  have hC : volume (B ×ˢ Ioc t (t + 2*π)) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top hB' ENNReal.ofReal_ne_top
  refine XiP.mean_zero P hC (fun L ω => measure_mono inter_subset_right) fun δ hδ => ?_
  refine XiP.seq_core P hL b z hI hI0 hId e r hr hν h315 fun φ ω m₀ hm₀ _ _ _ _ _ h7 => ?_
  have h2 := excS_zero (N := fun k => ((e.r * φ k : ℕ) : ℝ))
    (e := fun k => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) hL (fun k => Edge.edgeP e (π*α) (φ k))
    (fun j h1 => XiP.gap_ae P hL b z hI hI0 hId e r hr hν h315 h1 le_top) (h7.mono fun p hp => hp.toPtF)
    (fun k => Qplane_per (r (φ k) (ω k))) (fun k l => XiP.h_meas e _ _ l) (fun k => XiP.Qplane_meas _) hB hB' D t
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
  exact ⟨k, fun h3 => absurd h3 (not_le.2 hk)⟩

/-- **The count for the mean over the samples, in measure** (09_segments.tex:157-164): let χ_L(x,s) indicate that the segment of
length D that starts at the height π + s is strict with |Z - 1| + |W - 1| > e^{-√(rL)}.  For irrational α, all D and m, a compact
set K and ε > 0, the area of the points of K with Σ_{l<m} E_M χ_L(x, s+2la) ≥ 1 + ε tends to zero, a = πα, under the premises of
`diff_prob`.  The sample spaces are countable, in the paper they are finite. -/
theorem mean_count [∀ L, Countable (Ω L)] (D m : ℕ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε' : ε ≠ ⊤) :
    Tendsto (fun L => volume {p ∈ K | 1 + ε ≤ ∑ l ∈ Finset.range m, P L {ω | (p.1, p.2 + l * (2 * (π*α))) ∈
      excS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α D (Real.exp (-√((e.r * L : ℕ) : ℝ)))}})
      atTop (𝓝 0) := by
  classical
  let X : ∀ L, Ω L → Set (ℝ × ℝ) := fun L ω =>
    excS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) α D (Real.exp (-√((e.r * L : ℕ) : ℝ)))
  have mX : ∀ L ω, MeasurableSet (X L ω) := fun L ω => excS_meas (fun l => XiP.h_meas e _ _ l) (XiP.Qplane_meas _) α D _
  -- the number of exceptional translates
  let c : ∀ L, Ω L → ℝ × ℝ → ℕ := fun L ω p =>
    (Finset.filter (fun l : ℕ => (p.1, p.2 + l * (2 * (π*α))) ∈ X L ω) (Finset.range m)).card
  have mc : ∀ L ω, Measurable (c L ω) := fun L ω => by
    simp only [c, Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun l _ => Measurable.ite ?_ measurable_const measurable_const
    exact (show Measurable fun p : ℝ × ℝ => (p.1, p.2 + l * (2 * (π*α))) by fun_prop) (mX L ω)
  have mS : ∀ L ω, MeasurableSet {p | 1 < c L ω p} := fun L ω => measurableSet_lt measurable_const (mc L ω)
  have hA : Tendsto (fun L => ∫⁻ ω, volume {p ∈ K | 1 < c L ω p} ∂P L) atTop (𝓝 0) := by
    refine XiP.mean_zero P hK.measure_lt_top.ne (fun L ω => measure_mono fun p hp => hp.1) fun δ hδ => ?_
    refine XiP.seq_core P hL b z hI hI0 hId e r hr hν h315 fun φ ω m₀ hm₀ _ _ _ _ _ h7 => ?_
    have h1 := count_ae (N := fun k => ((e.r * φ k : ℕ) : ℝ))
      (e := fun k => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ k)) (Q := fun k => Qplane (r (φ k) (ω k))) hL
      (fun k => Edge.edgeP e (π*α) (φ k)) (fun j h1 => XiP.gap_ae P hL b z hI hI0 hId e r hr hν h315 h1 le_top)
      (h7.mono fun p hp => hp.toPtF)
    have h2 := XiP.vol_zero hK (S := fun k => {p ∈ K | 1 < c (φ k) (ω k) p}) (fun k => hK.measurableSet.inter (mS _ _))
      (fun k p hp => hp.1) (h1.mono fun p hp _ => (hp m D).mono fun k hk h3 => absurd h3.2 (not_lt.2 (by convert hk)))
    obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
    exact ⟨k, fun h3 => absurd h3 (not_le.2 hk)⟩
  -- at most one on the good event and at most m on its complement
  have hB : ∀ L p, ∑ l ∈ Finset.range m, P L {ω | (p.1, p.2 + l * (2 * (π*α))) ∈ X L ω} ≤ 1 + m * P L {ω | 1 < c L ω p} :=
    fun L p => by
    calc _ = ∑ l ∈ Finset.range m, ∫⁻ ω, {ω | (p.1, p.2 + l * (2 * (π*α))) ∈ X L ω}.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P L := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
      _ = ∫⁻ ω, ∑ l ∈ Finset.range m, {ω | (p.1, p.2 + l * (2 * (π*α))) ∈ X L ω}.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P L :=
          (lintegral_finsetSum _ fun l _ => Measurable.of_discrete).symm
      _ ≤ ∫⁻ ω, (1 + m * {ω | 1 < c L ω p}.indicator (fun _ => (1:ℝ≥0∞)) ω) ∂P L := by
          refine lintegral_mono fun ω => ?_
          have h1 : ∑ l ∈ Finset.range m, {ω | (p.1, p.2 + l * (2 * (π*α))) ∈ X L ω}.indicator (fun _ => (1:ℝ≥0∞)) ω =
              (c L ω p : ℝ≥0∞) := by
            simp only [indicator_apply, mem_ofPred_eq, c]
            rw [Finset.sum_boole]
          beta_reduce
          rw [h1]
          by_cases h2 : 1 < c L ω p
          · rw [indicator_of_mem (show ω ∈ {ω | 1 < c L ω p} from h2), mul_one]
            have h3 : c L ω p ≤ m := (Finset.card_filter_le _ _).trans (Finset.card_range m).le
            exact (by exact_mod_cast h3 : (c L ω p : ℝ≥0∞) ≤ m).trans le_add_self
          · rw [indicator_of_notMem (show ω ∉ {ω | 1 < c L ω p} from h2), mul_zero, add_zero]
            exact_mod_cast not_lt.1 h2
      _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ Measurable.of_discrete, lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
  have hD : ∀ L, volume {p ∈ K | 1 + ε ≤ ∑ l ∈ Finset.range m, P L {ω | (p.1, p.2 + l * (2 * (π*α))) ∈ X L ω}} ≤
      (m * ∫⁻ ω, volume {p ∈ K | 1 < c L ω p} ∂P L) / ε := fun L => by
    have m2 : Measurable (Function.uncurry fun (p : ℝ × ℝ) (ω : Ω L) => {q | 1 < c L ω q}.indicator (fun _ => (1:ℝ≥0∞)) p) :=
      measurable_from_prod_countable_left fun ω => measurable_const.indicator (mS L ω)
    have eg : ∀ p, P L {ω | 1 < c L ω p} = ∫⁻ ω, {q | 1 < c L ω q}.indicator (fun _ => (1:ℝ≥0∞)) p ∂P L := fun p => by
      have h1 : (fun ω => {q | 1 < c L ω q}.indicator (fun _ => (1:ℝ≥0∞)) p) = {ω | 1 < c L ω p}.indicator fun _ => 1 := by
        ext ω; simp only [indicator_apply, mem_ofPred_eq]
      rw [h1, lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
    have mg : Measurable fun p => P L {ω | 1 < c L ω p} := by
      rw [funext eg]; exact m2.lintegral_prod_right'
    have e1 : ∫⁻ p in K, P L {ω | 1 < c L ω p} = ∫⁻ ω, volume {p ∈ K | 1 < c L ω p} ∂P L := by
      simp only [eg]
      rw [lintegral_lintegral_swap m2.aemeasurable]
      refine lintegral_congr fun ω => ?_
      rw [lintegral_indicator_const (mS L ω), one_mul, Measure.restrict_apply (mS L ω)]
      congr 1; ext p; exact and_comm
    calc _ ≤ volume.restrict K {p | ε ≤ m * P L {ω | 1 < c L ω p}} := by
          rw [Measure.restrict_apply (measurableSet_le measurable_const (mg.const_mul _))]
          exact measure_mono fun p hp => ⟨ENNReal.le_of_add_le_add_left ENNReal.one_ne_top (hp.2.trans (hB L p)), hp.1⟩
      _ ≤ (∫⁻ p in K, m * P L {ω | 1 < c L ω p}) / ε := meas_ge_le_lintegral_div (mg.const_mul _).aemeasurable hε hε'
      _ = _ := by rw [lintegral_const_mul _ mg, e1]
  have hE : Tendsto (fun L => (m * ∫⁻ ω, volume {p ∈ K | 1 < c L ω p} ∂P L) / ε) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul hA (a := (m : ℝ≥0∞)) (Or.inr (ENNReal.natCast_ne_top m)))
      (b := ε) (Or.inr hε)
    simpa using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun _ => zero_le) hD

/-- **(5.3) in measure for the product of the sampling law and area, from the count of exceptional segments**
(09_segments.tex:32-33, 71-75, 150-167): for irrational α, every row R, D = D_R, a = πα, and a compact subset K of the strip
|y| < πc_R, the mean over the samples of the area of the points of K at which the potential V_L of the roots satisfies
|V_L(φ_D+y+(D-1)a, x) - V_L(φ_D+y-(D-1)a, x) - I_D(x,y)| ≥ ε tends to zero.  The premises and the conclusion are those of
`diff_prob` for an infinite table; the proof uses `ED_count` in place of `ED_zero`. -/
theorem diff_count {R : ℕ} (hR : 1 ≤ R) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, |p.2| < π * (row α R).c)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫⁻ ω, volume {p ∈ K | ε ≤
      |VC (rootM (e.r * L) (cylP ∘ r L ω)) ((phD α R + p.2 + ((row α R).u + (row α R).v - 1) * (π*α) : ℝ) : Circ) p.1 -
        VC (rootM (e.r * L) (cylP ∘ r L ω)) ((phD α R + p.2 - ((row α R).u + (row α R).v - 1) * (π*α) : ℝ) : Circ) p.1 -
        I R p.1 p.2|} ∂P L) atTop (𝓝 0) := by
  refine XiP.mean_zero P hK.measure_lt_top.ne (fun L ω => measure_mono fun p hp => hp.1) fun δ hδ => ?_
  refine XiP.seq_core P hL b z hI hI0 hId e r hr hν h315 fun φ ω m₀ hm₀ _ _ _ _ h6 h7 => ?_
  have hED := ED_count hL (V := fun x s => VP m₀ s x) (fun k => Edge.edgeP e (π*α) (φ k))
    (fun j h1 => XiP.gap_ae P hL b z hI hI0 hId e r hr hν h315 h1 le_top) (fun k => Qplane_per (r (φ k) (ω k)))
    (fun k l => XiP.h_meas e _ _ l) (fun k => XiP.Qplane_meas _) (VC_meas₂ m₀) (fun x s j => VP_per m₀ j rfl x) h7 hR
  have h2 := XiP.vol_diff (J := I R) hK hKs
    (fun p hp => prim_unique (eq_prim hL b z hI hI0 hId) (eq_prim_J hL b z) hR le_top p.1 (hKs p hp)) h6 hED hε
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hδ)).exists
  exact ⟨k, fun h3 => absurd h3 (not_le.2 hk)⟩

end Prob

/-! ### Rational angles -/

/-- **The subdivision of a period visits every strict segment up to period shifts** (09_segments.tex:146-148): at α = p/s ≤ 1/2,
for x ≠ 0 and an orbit that starts at an edge at distance less than π/s from π, every strict segment lies in one of the periods
[ms, (m+1)s]. -/
theorem strict_in_period {α : ℝ} {J : ℕ} (hJ : Complete α J) {x s : ℝ} (hx : x ≠ 0) (hs0 : |s| < π * (row α J).c) {i j : ℕ}
    (hs : StrictSeg (hT α x s) i j) :
    ∃ m : ℕ, m * ((row α J).u + (row α J).v) ≤ i ∧ j ≤ (m+1) * ((row α J).u + (row α J).v) := by
  have hπ := Real.pi_pos
  obtain ⟨hc, p, hp, -, -⟩ := hJ.rational
  have hS : 1 ≤ (row α J).u + (row α J).v := by have := (hJ.inv J le_rfl).v_pos; omega
  set S := (row α J).u + (row α J).v with hSd
  have hS0 : (0:ℝ) < S := by exact_mod_cast hS
  have hp' : (S:ℝ) * α = p := by rw [mul_comm]; exact (eq_div_iff hS0.ne').1 hp
  rw [hc] at hs0
  have h0 : dpi (π + s) ≤ |s| := by
    have := dpi_le (π + s) 0
    simpa using this
  have h1 : ∀ l : ℕ, |s| ≤ dpi (π + (s + 2 * l * (π*α))) := fun l => by
    obtain ⟨n, hn⟩ := dpi_attained (π + (s + 2 * l * (π*α)))
    rw [hn]
    have e1 : π + (s + 2 * l * (π*α)) - π - 2 * π * n = s + 2 * (π / S) * ((l * p - n * S : ℤ) : ℝ) := by
      push_cast; rw [← hp']; field_simp; ring
    rw [e1]
    have hw : 0 < π / S := by positivity
    have hs1 : |s| < π / S := by rw [mul_one_div] at hs0; exact hs0
    by_cases h : (l * p - n * S : ℤ) = 0
    · rw [h]; simp
    · have h2 : (1:ℝ) ≤ |((l * p - n * S : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
      have h3 : 2 * (π / S) ≤ |2 * (π / S) * ((l * p - n * S : ℤ) : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (π / S))]
        nlinarith
      have h4 := abs_sub (s + 2 * (π / S) * ((l * p - n * S : ℤ) : ℝ)) s
      rw [add_sub_cancel_left] at h4
      linarith
  refine ⟨i / S, Nat.div_mul_le_self i S, ?_⟩
  by_contra hc2
  have h2 : i < (i / S + 1) * S := by
    have := Nat.lt_div_mul_add (a := i) (b := S) (by omega)
    rw [add_mul, one_mul]; exact this
  obtain ⟨h3, -⟩ := hs.2 _ h2 (not_le.1 hc2)
  unfold hT at h3
  rw [Th_lt hx] at h3
  have e2 : ∀ m : ℕ, π + (s + 2 * ((m * S : ℕ) : ℝ) * (π*α)) = π + s + 2 * π * (((m : ℤ) * p : ℤ) : ℝ) := fun m => by
    push_cast; rw [← hp']; ring
  rw [e2, dpi_shift] at h3
  linarith [h1 i]

#print axioms Lim.weak_prob
#print axioms avg_le
#print axioms excS_prob
#print axioms mean_count
#print axioms diff_count
#print axioms strict_in_period

end XXZ.AnnalsGibbs.TBA.Ang
end
