import StringsIX.OpSegIrrational
import StringsIX.OpSegPeriod

/-! At a rational angle the period itself supplies the enclosing
segment. The two cycle identities control the initial Z and W.
The remainder of the proof uses the same path of strict comparisons. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
set_option maxHeartbeats 1300000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

variable {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {T : Type} [TopologicalSpace T] {t : T}
  {w : Prob.Weights ι} {a : ℝ} {n D : ℕ} {s : Sigma ι → ℝ} {I : Point → ℝ}
  {q h : Sigma ι → Point → ℕ → ℂ} {z : Point}

def Cycle (a : ℝ) (n D : ℕ) (w : Prob.Weights ι) (q h : Sigma ι → Point → ℕ → ℂ)
    (s : Sigma ι → ℝ) (I : Point → ℝ) (t : T) (z : Point) : Prop :=
  ∀ b < n, b+D ≤ n → Strict (shifted (H a z) b) 0 n →
    ∃ d : Data T (Sigma ι), d.H = shifted (H a z) b ∧ d.law t = Prob.large w ∧ d.s t = s ∧
      (∀ i k : ℕ, k ≤ n → Strict d.H i k →
        ∃ e : d.Pair i k, i = b → k = b+D → e.a t - d.H b = I z) ∧
      (∀ᶠ y in d.law t, Translation (d.q t y) (d.h t y) (q y z) (h y z) b D) ∧
      ∀ᶠ y in d.law t, ∃ ω : ℂ, ω^2 = 1 ∧
        d.q t y n = ω * d.q t y 0 ∧ d.q t y (n+1) = ω * d.q t y 1 ∧
        ‖C (d.q t y) (d.h t y) 0 n / d.h t y 0‖ +
          ‖C (d.q t y) (d.h t y) 0 n / d.h t y n‖ ≤ 28*Real.exp (-d.γ*d.s t y)

variable [PreconnectedSpace T]

theorem Cycle.rate (p : Cycle a n D w q h s I t z) (hn : 0 < n)
    (he : ∀ i j : ℤ, H a z i = H a z j ↔ (n:ℤ) ∣ i-j)
    (hz : test a D z) :
    Tendsto (fun y => Real.log ‖q y z D‖ / s y - Real.log ‖q y z 1‖ / s y)
      (Prob.large w) (𝓝 (I z)) := by
  obtain ⟨b,hb,hD,ho,hi⟩ := period_enclosure hn he hz
  obtain ⟨d,hh,hw,hd,hp,ht,hc⟩ := p b hb hD ho
  have hcmp : d.Comparisons 0 n :=
    ⟨hh.symm ▸ ho,by rwa [hh],fun i k _ hk h => ⟨(hp i k hk h).choose⟩⟩
  have h0 : rotate a 0 z = z := by
    change (z.1,z.2 + (0:ℕ) • ((2*a:ℝ) : AddCircle (2*Real.pi))) = z
    simp
  have hu : Strict d.H b (b+D) := by
    rw [hh]
    exact strict_rotate a z b 0 D (by rw [h0]; exact hz)
  obtain ⟨e,he'⟩ := hp b (b+D) hD hu
  have hr := hcmp.period_difference t hc (Nat.zero_le _) hD hu e
  rw [← hw,← hd,← he' rfl rfl]
  unfold Rate at hr
  refine hr.congr' ?_
  filter_upwards [ht,e.regular t] with y hy hy'
  obtain ⟨r,c,hR,_,htr⟩ := hy.coefficients
  obtain ⟨⟨_,hu⟩,hv,_⟩ := endpoints_ne hy'
  rw [(htr D (by omega)).1] at hu
  rw [(htr 1 (by omega)).1] at hv
  rw [(htr D (by omega)).1,(htr 1 (by omega)).1,mul_div_mul_left _ _ hR,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr (mul_ne_zero_iff.mp hu).2)
      (norm_ne_zero_iff.mpr (mul_ne_zero_iff.mp hv).2),sub_div]

theorem rational_difference {r : ℚ}
    {μ : Measure ℝ} {ν : Measure (AddCircle (2*Real.pi))}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    (hq : ∀ y k, Measurable fun z => q y z k)
    (hI : Measurable I)
    (hp : ∀ᵐ z ∂μ.prod ν, Cycle (r*Real.pi) r.den D w q h s I t z)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫ z, Prob.event_probability w
      (discrepancy (test (r*Real.pi) D) D q s I ε) L z ∂μ.prod ν) atTop (𝓝 0) := by
  refine Prob.integrated_large
    (discrepancy_measurable (test_measurable (r*Real.pi) D) hq hI s ε) ?_
  filter_upwards [periodic_heights μ ν (r*Real.pi),hp] with z hz hp'
  rw [rational_order] at hz
  by_cases ht : test (r*Real.pi) D z
  · have hr := hp'.rate r.pos hz ht
    filter_upwards [hr.eventually (Metric.ball_mem_nhds _ hε)] with y hy
    rw [Real.dist_eq] at hy
    exact fun h => hy.not_ge h.2
  exact Eventually.of_forall fun _ h => ht h.1

#print axioms XXZ.StringsIX.Segment.Plane.Cycle.rate
#print axioms XXZ.StringsIX.Segment.Plane.rational_difference
end XXZ.StringsIX.Segment.Plane
end
