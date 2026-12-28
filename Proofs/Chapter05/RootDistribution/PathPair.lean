import Original56.PathPoint

/-!
The path argument of Lemma 5.1 for the chains: the limits of [A_ij]_L, [B_ij]_L, [C_ij]_L, [ξ]_L at every point of the path, one
exponent for the whole path, and the root ξ near 0 (09_segments.tex:102-106, 121-140).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original.Sel
open Bridge Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos)
open XXZ.StringsIX.Segment.Plane (Schedule Index spectral)
open Step61.Site.Fusion.Spin.MetricForm
open Product.ScalarQuotient (Interior)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩


section Generic
open StringsIX.Segment StringsIX.Segment.Plane

theorem rate_abs {β : Type*} {l : Filter β} {s : β → ℝ} {f : β → ℂ} {x : ℝ} (h : StringsIX.Segment.Rate l s f x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y in l, |lg (s y) (f y) - x| < ε := by
  have h1 := Metric.tendsto_nhds.1 (show Tendsto (fun y => Real.log ‖f y‖ / s y) l (𝓝 x) from h) ε hε
  filter_upwards [h1] with y hy
  rw [Real.dist_eq] at hy
  exact hy

variable {T β : Type} [TopologicalSpace T] {D : StringsIX.Segment.Data T β} {i k j : ℕ}

/-- [A_ij] + [B_ij] = H_i + H_j. -/
theorem pair_sum (e : D.Pair i j) (t : T) : e.a t + e.b t = D.H i + D.H j := by
  have := D.proper t
  have h1 : StringsIX.Segment.Rate (D.law t) (D.s t)
      (fun y => StringsIX.Segment.A (D.q t y) (D.h t y) i j / D.h t y i) (e.a t - D.H i) := by
    have ha := e.left t
    have he := D.edge t i
    unfold StringsIX.Segment.Rate at ha he ⊢
    refine (ha.sub he).congr' ?_
    filter_upwards [e.regular t] with y hy
    obtain ⟨⟨hA, -⟩, hi, -⟩ := StringsIX.Segment.factors_ne hy
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hi), sub_div]
  have h3 := tendsto_nhds_unique (e.right t) (D.norm_rates e.inversion t h1).2
  linarith

/-- 09_segments.tex:131-140 for the abstract data: the deterministic limit of [ξ] is continuous, starts negative, stays ≤ -2γ. -/
theorem select_rate [PreconnectedSpace T] (l : D.Pair i k) (r : D.Pair k j) (e : D.Pair i j)
    (hl : StringsIX.Segment.Data.Ready l) (hr : StringsIX.Segment.Data.Ready r) (hik : i + 1 < k) (hkj : k + 1 < j) :
    ∃ x : T → ℝ, Continuous x ∧ x D.start < 0 ∧ (∀ t, x t ≤ -2 * D.γ) ∧
      ∀ t, StringsIX.Segment.Rate (D.law t) (D.s t) (D.splitX i k j t) (x t) ∧ ∀ᶠ y in D.law t, D.splitX i k j t y ≠ 0 := by
  rcases hl with h | ⟨c, hc, -, hl₀, hcl⟩
  · omega
  rcases hr with h | ⟨e', he, hr₀, -, her⟩
  · omega
  have hneg : c D.start + e' D.start - (l.b D.start + r.a D.start) < 0 := sub_neg.mpr (add_lt_add hl₀ hr₀)
  have rate (t : T) : StringsIX.Segment.Rate (D.law t) (D.s t) (D.splitX i k j t) (c t + e' t - (l.b t + r.a t)) := by
    apply StringsIX.Segment.xi_rate (hcl t).1 (her t).1 (l.right t) (r.left t)
    exact (hcl t).2.and ((her t).2.and ((l.regular t).and (r.regular t)))
  have aux (t : T) : StringsIX.Segment.Realized D.γ (c t + e' t - (l.b t + r.a t)) := by
    have := D.proper t
    apply StringsIX.Segment.select (D.scale t) (rate t)
    filter_upwards [l.inversion t, r.inversion t, e.inversion t,
      (D.tolerance t).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x h1 h2 h3 h4
    exact StringsIX.Segment.actual_close l.len r.len h1 h2 h3 h4.le
  have cg : Continuous fun t => c t + e' t - (l.b t + r.a t) := (hc.add he).sub (l.cb.add r.ca)
  refine ⟨fun t => c t + e' t - (l.b t + r.a t), cg, hneg, fun t => StringsIX.Segment.path (a := D.start) isPreconnected_univ
    cg.continuousOn D.pos (Set.mem_univ _) hneg (fun u _ => aux u) t (Set.mem_univ _), fun t => ⟨rate t, ?_⟩⟩
  filter_upwards [(hcl t).2, (her t).2, l.regular t, r.regular t] with y h1 h2 h3 h4
  exact div_ne_zero (mul_ne_zero h1 h2)
    (mul_ne_zero (StringsIX.Segment.factors_ne h3).1.2 (StringsIX.Segment.factors_ne h4).1.1)

end Generic

section Path
variable {per : Bool} {α a g : ℝ} (G : General.Frames per (π*α) a g) (h0 : 0 < α) (h1 : α ≤ 1/2) {T : Type} [TopologicalSpace T]
  [PreconnectedSpace T] {d : Schedule T} {r₀ : T} {zf νf : T → ℝ} (ht : General.Thermal d r₀ (π*α) zf νf)
include h0 h1 ht

/-- **The inputs of the path argument for the chains** at almost every point: for every J one exponent γ > 0 for all strict
segments inside [0,J] and all parameters τ; the limits (3.15) of [A_ij]_L, [B_ij]_L at every τ, with I(τ) continuous and its value
at b = z = 0; p_ij = 1 + O(e^{-γrL}) (Proposition 3.2); the exponents of the edges; no ties at interior maxima. -/
theorem pairs_path : ∀ᵐ p : ℝ × ℝ, ∀ J : ℕ, ∃ γ : ℝ, 0 < γ ∧
    (∀ (τ : T) (i : ℕ) (ε : ℝ), 0 < ε →
      Likely (pathLaw G d τ) fun L _ => |lg (nA per a g L) (eA per α a g L p i) - hT α p.1 p.2 i| < ε) ∧
    (∀ i j, j ≤ J → StrictSeg (hT α p.1 p.2) i j → i + 1 < j → ∃ k, MaxAt (hT α p.1 p.2) i k j) ∧
    ∀ i j, j ≤ J → StrictSeg (hT α p.1 p.2) i j → ∃ I : T → ℝ, Continuous I ∧
      I r₀ = Seg.cD (j-i) * (hT α p.1 p.2 j - hT α p.1 p.2 i) ∧ ∀ τ,
      (∀ ε : ℝ, 0 < ε → Likely (pathLaw G d τ) fun L ω =>
        PairAt (nA per a g L) (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i j
          (hT α p.1 p.2 i + I τ) (hT α p.1 p.2 j - I τ) ε) ∧
      Likely (pathLaw G d τ) fun L ω =>
        ‖Seg.p (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i j - 1‖ ≤ Real.exp (-(γ * nA per a g L)) := by
  filter_upwards [comparisons_path G h0 h1 ht] with p hp J
  obtain ⟨hz, γ, hγ, hC⟩ := hp J
  have eH := dat_H G d r₀ p hz hγ
  refine ⟨γ, hγ, fun τ i ε hε => ?_, fun i j hj hs hij => ?_, fun i j hj hs => ?_⟩
  · refine transfer G d r₀ (hz := hz) (hγ := hγ) τ (R := fun N h _ => |lg N (h i) - hT α p.1 p.2 i| < ε)
      (fun N h Q c ς hc hς H => ?_) ?_
    · have H' : |lg N (c * h i) - hT α p.1 p.2 i| < ε := H
      rwa [lg_cs hc] at H'
    · have h3 := rate_abs ((dat G d r₀ p hz hγ).edge τ i) hε
      rw [congrFun eH i] at h3
      exact h3
  · have h3 := (hC i j hj hs).distinct
    rw [eH] at h3
    exact exists_maxAt hij h3
  have c := hC i j hj hs
  obtain ⟨e⟩ := c.pairs i j le_rfl le_rfl c.strict
  refine ⟨fun τ => e.a τ - hT α p.1 p.2 i, e.ca.sub continuous_const, ?_, fun τ => ⟨fun ε hε => ?_, ?_⟩⟩
  · have h2 := e.first
    rw [dat_start G d r₀ p hz hγ, eH] at h2
    change e.a r₀ - hT α p.1 p.2 i = _
    rw [h2]
    unfold StringsIX.Segment.origin StringsIX.Segment.weight Seg.cD
    ring
  · have r3 := pair_sum e τ
    rw [eH] at r3
    refine transfer G d r₀ (hz := hz) (hγ := hγ) τ (R := fun N h Q => PairAt N h Q i j
      (hT α p.1 p.2 i + (e.a τ - hT α p.1 p.2 i)) (hT α p.1 p.2 j - (e.a τ - hT α p.1 p.2 i)) ε)
      (fun N h Q c ς hc hς H => pairAt_cs hc hς H) ?_
    rw [show hT α p.1 p.2 i + (e.a τ - hT α p.1 p.2 i) = e.a τ by ring,
      show hT α p.1 p.2 j - (e.a τ - hT α p.1 p.2 i) = e.b τ by linarith]
    filter_upwards [e.regular τ, rate_abs (e.left τ) hε, rate_abs (e.right τ) hε] with y k0 k1 k2
    have k3 := (StringsIX.Segment.factors_ne k0).1
    exact ⟨⟨k3.1, k1⟩, k3.2, k2⟩
  · refine transfer G d r₀ (hz := hz) (hγ := hγ) τ (R := fun N h Q => ‖Seg.p h Q i j - 1‖ ≤ Real.exp (-(γ * N)))
      (fun N h Q c ς hc hς H => near_cs hc hς H) ?_
    filter_upwards [e.inversion τ] with y hy
    rw [neg_mul] at hy
    exact hy

/-- 09_segments.tex:102-106: the quadratic equation, its two roots, and one exponent for all parameters. -/
theorem roots_path : ∀ᵐ p : ℝ × ℝ, ∀ i k j, StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j → ∃ γ : ℝ, 0 < γ ∧
    ∀ τ, Likely (pathLaw G d τ) fun L ω =>
      RootsAt (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j (Real.exp (-(γ * nA per a g L))) := by
  filter_upwards [comparisons_path G h0 h1 ht] with p hp i k j hs hk
  obtain ⟨hz, γ, hγ, hC⟩ := hp j
  have c := hC i j le_rfl hs
  have eH := dat_H G d r₀ p hz hγ
  obtain ⟨l⟩ := c.pairs i k le_rfl hk.2.1.le (by rw [eH]; exact hs.left hk)
  obtain ⟨r⟩ := c.pairs k j hk.1.le le_rfl (by rw [eH]; exact hs.right hk)
  obtain ⟨m⟩ := c.pairs i j le_rfl le_rfl c.strict
  refine ⟨γ, hγ, fun τ => ?_⟩
  refine transfer G d r₀ (hz := hz) (hγ := hγ) τ (R := fun N h Q => RootsAt h Q i k j (Real.exp (-(γ * N))))
    (fun N h Q c ς hc hς H => rootsAt_cs hc hς H) ?_
  filter_upwards [l.inversion τ, r.inversion τ, m.inversion τ,
    ((dat G d r₀ p hz hγ).tolerance τ).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with y k1 k2 k3 k4
  have k5 := roots_of_near (h := (dat G d r₀ p hz hγ).h τ y) (Q := (dat G d r₀ p hz hγ).q τ y) hk.1 hk.2.1 k1 k2 k3 k4.le
  rw [neg_mul] at k5
  exact k5

/-- 09_segments.tex:131-140: the limit of [ξ]_L is continuous along the path, starts negative and stays in (-∞,-γ]. -/
theorem rate_path : ∀ᵐ p : ℝ × ℝ, ∀ i k j, StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j → i + 1 < k → k + 1 < j →
    ∃ γ : ℝ, 0 < γ ∧ ∃ x : T → ℝ, Continuous x ∧ x r₀ < 0 ∧ (∀ τ, x τ ≤ -γ) ∧ ∀ τ, ∀ ε : ℝ, 0 < ε →
      Likely (pathLaw G d τ) fun L ω =>
        let ξ := Seg.xi (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j
        ξ ≠ 0 ∧ |lg (nA per a g L) ξ - x τ| < ε := by
  filter_upwards [comparisons_path G h0 h1 ht] with p hp i k j hs hk hik hkj
  obtain ⟨hz, γ, hγ, hC⟩ := hp j
  have c := hC i j le_rfl hs
  have eH := dat_H G d r₀ p hz hγ
  have sl : StringsIX.Segment.Strict (dat G d r₀ p hz hγ).H i k := by rw [eH]; exact hs.left hk
  have sr : StringsIX.Segment.Strict (dat G d r₀ p hz hγ).H k j := by rw [eH]; exact hs.right hk
  obtain ⟨l⟩ := c.pairs i k le_rfl hk.2.1.le sl
  obtain ⟨r⟩ := c.pairs k j hk.1.le le_rfl sr
  obtain ⟨m⟩ := c.pairs i j le_rfl le_rfl c.strict
  obtain ⟨x, hx, hx0, hx1, hx2⟩ :=
    select_rate l r m (c.trees le_rfl hk.2.1.le sl l).ready (c.trees hk.1.le le_rfl sr r).ready hik hkj
  rw [dat_start G d r₀ p hz hγ] at hx0
  refine ⟨2 * γ, by positivity, x, hx, hx0, fun τ => ?_, fun τ ε hε => ?_⟩
  · have h2 : x τ ≤ -2 * γ := hx1 τ
    linarith
  · refine transfer G d r₀ (hz := hz) (hγ := hγ) τ
      (R := fun N h Q => Seg.xi h Q i k j ≠ 0 ∧ |lg N (Seg.xi h Q i k j) - x τ| < ε)
      (fun N h Q c ς hc hς H => xiLim_cs hc hς H) ?_
    filter_upwards [(hx2 τ).2, rate_abs (hx2 τ).1 hε] with y k1 k2
    exact ⟨k1, k2⟩

/-- 09_segments.tex:121-129, 133-137: the limit c(τ) of [C_ij]_L is continuous, it is the limit of [B_ik]_L + [A_kj]_L - H_k, and
its value at b = z = 0 is the one of `Seg.start_lt`. -/
theorem C_path : ∀ᵐ p : ℝ × ℝ, ∀ i k j, StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j →
    ∃ c : T → ℝ, Continuous c ∧
      c r₀ = cE (hT α p.1 p.2) (fun x y => Seg.cD (y-x) * (hT α p.1 p.2 y - hT α p.1 p.2 x)) i k j ∧
      ∀ τ, ∀ ε : ℝ, 0 < ε → Likely (pathLaw G d τ) fun L ω =>
        ChildAt (nA per a g L) (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j (hT α p.1 p.2 k) (c τ) ε := by
  filter_upwards [comparisons_path G h0 h1 ht] with p hp i k j hs hk
  obtain ⟨hz, γ, hγ, hC⟩ := hp j
  have c := hC i j le_rfl hs
  have eH := dat_H G d r₀ p hz hγ
  have sl : StringsIX.Segment.Strict (dat G d r₀ p hz hγ).H i k := by rw [eH]; exact hs.left hk
  have sr : StringsIX.Segment.Strict (dat G d r₀ p hz hγ).H k j := by rw [eH]; exact hs.right hk
  obtain ⟨l⟩ := c.pairs i k le_rfl hk.2.1.le sl
  obtain ⟨r⟩ := c.pairs k j hk.1.le le_rfl sr
  obtain ⟨m⟩ := c.pairs i j le_rfl le_rfl c.strict
  have hl := (c.trees le_rfl hk.2.1.le sl l).ready
  have hr := (c.trees hk.1.le le_rfl sr r).ready
  refine ⟨fun τ => l.b τ + r.a τ - hT α p.1 p.2 k, (l.cb.add r.ca).sub continuous_const, ?_, fun τ ε hε => ?_⟩
  · have h4 := l.last
    have h5 := r.first
    rw [dat_start G d r₀ p hz hγ, eH] at h4 h5
    change l.b r₀ + r.a r₀ - hT α p.1 p.2 k = hT α p.1 p.2 k - Seg.cD (k-i) * (hT α p.1 p.2 k - hT α p.1 p.2 i) +
      Seg.cD (j-k) * (hT α p.1 p.2 j - hT α p.1 p.2 k)
    rw [h4, h5]
    unfold StringsIX.Segment.origin StringsIX.Segment.weight Seg.cD
    ring
  · have h3 := StringsIX.Segment.parent_rate ((dat G d r₀ p hz hγ).scale τ) (l.right τ) (r.left τ)
      ((dat G d r₀ p hz hγ).edge τ k) (((l.regular τ).and (r.regular τ)).mono fun _ hx =>
        StringsIX.Segment.conditions_of_p l.len r.len hx.1 hx.2) (StringsIX.Segment.Data.select_small l r m hl hr τ)
    have eK : (dat G d r₀ p hz hγ).H k = hT α p.1 p.2 k := congrFun eH k
    rw [eK] at h3
    refine transfer G d r₀ (hz := hz) (hγ := hγ) τ
      (R := fun N h Q => ChildAt N h Q i k j (hT α p.1 p.2 k) (l.b τ + r.a τ - hT α p.1 p.2 k) ε)
      (fun N h Q c ς hc hς H => childAt_cs hc hς H) ?_
    filter_upwards [h3.2, rate_abs h3.1 hε, rate_abs (l.right τ) (half_pos hε), rate_abs (r.left τ) (half_pos hε)]
      with y k0 k1 k2 k3
    refine ⟨k0, k1, ?_⟩
    have k2' : |lg ((dat G d r₀ p hz hγ).s τ y)
      (Fu ((dat G d r₀ p hz hγ).h τ y) ((dat G d r₀ p hz hγ).q τ y) (i+1) (k+1)) - l.b τ| < ε/2 := k2
    have k3' : |lg ((dat G d r₀ p hz hγ).s τ y)
      (Fu ((dat G d r₀ p hz hγ).h τ y) ((dat G d r₀ p hz hγ).q τ y) k j) - r.a τ| < ε/2 := k3
    rw [abs_lt] at k2' k3' ⊢
    constructor <;> linarith [k2'.1, k2'.2, k3'.1, k3'.2]

/-- **Lemma 5.1 along the path**, with one exponent for all parameters. -/
theorem small_path : ∀ᵐ p : ℝ × ℝ, ∀ i k j, StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j → ∃ γ : ℝ, 0 < γ ∧
    ∀ τ, Likely (pathLaw G d τ) fun L ω =>
      SmallAt (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j (42 * Real.exp (-(γ * nA per a g L))) := by
  filter_upwards [comparisons_path G h0 h1 ht] with p hp i k j hs hk
  obtain ⟨hz, γ, hγ, hC⟩ := hp j
  have c := hC i j le_rfl hs
  have eH := dat_H G d r₀ p hz hγ
  have sl : StringsIX.Segment.Strict (dat G d r₀ p hz hγ).H i k := by rw [eH]; exact hs.left hk
  have sr : StringsIX.Segment.Strict (dat G d r₀ p hz hγ).H k j := by rw [eH]; exact hs.right hk
  obtain ⟨l⟩ := c.pairs i k le_rfl hk.2.1.le sl
  obtain ⟨r⟩ := c.pairs k j hk.1.le le_rfl sr
  obtain ⟨m⟩ := c.pairs i j le_rfl le_rfl c.strict
  refine ⟨γ, hγ, fun τ => ?_⟩
  refine transfer G d r₀ (hz := hz) (hγ := hγ) τ (R := fun N h Q => SmallAt h Q i k j (42 * Real.exp (-(γ * N))))
    (fun N h Q c ς hc hς H => smallAt_cs hc hς H) ?_
  filter_upwards [StringsIX.Segment.Data.decay l r m (c.trees le_rfl hk.2.1.le sl l) (c.trees hk.1.le le_rfl sr r) τ,
    l.regular τ, r.regular τ] with y k1 k2 k3
  rw [neg_mul] at k1
  exact ⟨(StringsIX.Segment.factors_ne k2).1.2, (StringsIX.Segment.factors_ne k3).1.1, (StringsIX.Segment.factors_ne k2).2.1,
    (StringsIX.Segment.factors_ne k3).2.2, k1⟩

end Path

end XXZ.AnnalsGibbs.TBA.Original.Sel
end
