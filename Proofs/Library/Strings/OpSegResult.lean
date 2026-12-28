import StringsIX.OpSegFamily

/-! The two angle cases for actual families. After choosing a family
only the estimates along the path and, at a rational angle, the
cycle remainder bound are needed in addition to measurability of I.
The conclusion is convergence in measure for the product of the
sampling law and normalized area, restricted to strict segments. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Family
open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
set_option maxHeartbeats 1400000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T] {ι : ℕ → Type}
  [∀ L, Fintype (ι L)] (f : Family T ι)
  {μ : Measure ℝ} {ν : Measure (AddCircle (2*Real.pi))}
  [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
  {t : T} {D : ℕ} {I : Point → ℝ}

theorem irrational_difference (ha : Irrational (f.e.α / Real.pi)) (hI : Measurable I)
    (hp : ∀ᵐ z ∂μ.prod ν, f.Along t D I z) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫ z, Prob.event_probability (f.w t)
      (discrepancy (test f.e.α D) D (f.Q t) f.scale I ε) L z ∂μ.prod ν) atTop (𝓝 0) := by
  refine Plane.difference (t:=t) (h:=f.U) ha (Eventually.of_forall f.length)
    (f.mq t) (fun y j => f.mh y.1 j) hI ?_ hε
  have hn : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  filter_upwards [hp,hn] with z hp' hz
  exact f.paths hz hp'

theorem rational_difference {r : ℚ} (hr : 0 ≤ r) (ha : f.e.α = r*Real.pi) (hI : Measurable I)
    (hp : ∀ᵐ z ∂μ.prod ν, f.Around t r.den D I z) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => ∫ z, Prob.event_probability (f.w t)
      (discrepancy (test f.e.α D) D (f.Q t) f.scale I ε) L z ∂μ.prod ν) atTop (𝓝 0) := by
  have hn : (r.den:ℝ)*f.e.α = r.num.natAbs*Real.pi := by
    have hr' : 0 ≤ r.num := Rat.num_nonneg.mpr hr
    rw [ha,Rat.cast_def,← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast r.pos.ne'),
      Nat.cast_natAbs,abs_of_nonneg hr']
  rw [ha]
  refine Plane.rational_difference (r:=r) (t:=t) (h:=f.U) (f.mq t) hI ?_ hε
  have hz : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  filter_upwards [hp,hz] with z hp' hz'
  rw [← ha]
  exact f.cycle hz' hp' hn

#print axioms XXZ.StringsIX.Segment.Plane.Family.irrational_difference
#print axioms XXZ.StringsIX.Segment.Plane.Family.rational_difference
end XXZ.StringsIX.Segment.Plane.Family
end
