import Mathlib.Analysis.Complex.HasPrimitives

/-! A holomorphic primitive on a rectangle, possibly unbounded. We
split a path at a corner twice and reverse one path. The disk derivative
and reversal of a path come from Mathlib.Analysis.Complex.HasPrimitives
at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0).
Compare the rectangular statements in TauCeti/Analysis/Complex/HasPrimitives/Basic.lean
at 42c232351753f8efa24db70069ad189c0c6b22a0 (Lean 4.38.0-rc2).
Only the pinned mathlib is imported. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000

open MeasureTheory Metric

variable {X Y : Set ℝ} {f : ℂ → ℂ} {b z w : ℂ}

theorem row_integrable (hx : OrdConnected X) (hf : ContinuousOn f (X ×ℂ Y))
    {x u y : ℝ} (h₁ : x ∈ X) (h₂ : u ∈ X) (hy : y ∈ Y) :
    IntervalIntegrable (fun t : ℝ => f (t + y*I)) volume x u := by
  have h : MapsTo (fun t : ℝ => (t:ℂ) + y*I) (uIcc x u) (X ×ℂ Y) := by
    intro t ht
    simpa [mem_reProdIm] using And.intro (hx.uIcc_subset h₁ h₂ ht) hy
  exact (hf.comp (by fun_prop) h).intervalIntegrable

theorem column_integrable (hy : OrdConnected Y) (hf : ContinuousOn f (X ×ℂ Y))
    {x y v : ℝ} (hx : x ∈ X) (h₁ : y ∈ Y) (h₂ : v ∈ Y) :
    IntervalIntegrable (fun t : ℝ => f (x + (t:ℂ)*I)) volume y v := by
  have h : MapsTo (fun t : ℝ => (x:ℂ) + t*I) (uIcc y v) (X ×ℂ Y) := by
    intro t ht
    simpa [mem_reProdIm] using And.intro hx (hy.uIcc_subset h₁ h₂ ht)
  exact (hf.comp (by fun_prop) h).intervalIntegrable

theorem path_row (hx : OrdConnected X) (hf : ContinuousOn f (X ×ℂ Y))
    (hb : b ∈ X ×ℂ Y) (hz : z ∈ X ×ℂ Y) (hw : w ∈ X ×ℂ Y)
    (he : z.im = b.im) :
    wedgeIntegral b z f + wedgeIntegral z w f = wedgeIntegral b w f := by
  simp only [wedgeIntegral,he,intervalIntegral.integral_same,smul_zero,add_zero]
  rw [← add_assoc,intervalIntegral.integral_add_adjacent_intervals
    (row_integrable hx hf hb.1 hz.1 hb.2) (row_integrable hx hf hz.1 hw.1 hb.2)]

theorem path_column (hy : OrdConnected Y) (hf : ContinuousOn f (X ×ℂ Y))
    (hb : b ∈ X ×ℂ Y) (hz : z ∈ X ×ℂ Y) (hw : w ∈ X ×ℂ Y)
    (he : z.re = w.re) :
    wedgeIntegral b z f + wedgeIntegral z w f = wedgeIntegral b w f := by
  simp only [wedgeIntegral,he,intervalIntegral.integral_same,zero_add]
  rw [add_assoc,← smul_add,intervalIntegral.integral_add_adjacent_intervals
    (column_integrable hy hf hw.1 hb.2 hz.2) (column_integrable hy hf hw.1 hz.2 hw.2)]

theorem reverse_path (hx : OrdConnected X) (hy : OrdConnected Y)
    (hf : DifferentiableOn ℂ f (X ×ℂ Y)) (hz : z ∈ X ×ℂ Y) (hw : w ∈ X ×ℂ Y) :
    wedgeIntegral z w f = -wedgeIntegral w z f := by
  exact hf.isConservativeOn z w (fun _ h =>
    ⟨hx.uIcc_subset hz.1 hw.1 h.1,hy.uIcc_subset hz.2 hw.2 h.2⟩)

theorem path_add (hx : OrdConnected X) (hy : OrdConnected Y)
    (hf : DifferentiableOn ℂ f (X ×ℂ Y))
    (hb : b ∈ X ×ℂ Y) (hz : z ∈ X ×ℂ Y) (hw : w ∈ X ×ℂ Y) :
    wedgeIntegral b z f + wedgeIntegral z w f = wedgeIntegral b w f := by
  let c : ℂ := ⟨z.re,b.im⟩
  have hc : c ∈ X ×ℂ Y := ⟨hz.1,hb.2⟩
  have h : wedgeIntegral c z f + wedgeIntegral z w f = wedgeIntegral c w f := by
    rw [reverse_path hx hy hf hc hz,reverse_path hx hy hf hz hw,reverse_path hx hy hf hc hw,
      ← path_column hy hf.continuousOn hw hz hc rfl]
    abel
  rw [← path_row hx hf.continuousOn hb hc hz rfl,add_assoc,h]
  exact path_row hx hf.continuousOn hb hc hw rfl

theorem path_deriv (hx : OrdConnected X) (hy : OrdConnected Y)
    (hf : DifferentiableOn ℂ f (X ×ℂ Y))
    (hb : b ∈ X ×ℂ Y) (hz : X ×ℂ Y ∈ 𝓝 z) :
    HasDerivAt (fun w => wedgeIntegral b w f) (f z) z := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hz
  have hd := (hf.mono hsub).isConservativeOn.hasDerivAt_wedgeIntegral
    (hf.continuousOn.mono hsub) (mem_ball_self hr)
  refine (hd.const_add (wedgeIntegral b z f)).congr_of_eventuallyEq ?_
  filter_upwards [hz] with w hw
  exact (path_add hx hy hf hb (mem_of_mem_nhds hz) hw).symm


#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.row_integrable
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.column_integrable
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.path_row
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.path_column
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.reverse_path
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.path_add
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.path_deriv
end XXZ.StringsIX.Resonance.Opp.Primitive
end
