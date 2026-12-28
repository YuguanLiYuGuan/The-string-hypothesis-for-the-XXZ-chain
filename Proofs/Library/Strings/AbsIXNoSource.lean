import StringsIX.AbsIXSupport
import StringsIX.AbsIXDifference

/-! The source of the extracted potential misses both open strips adjacent
to the closest edge, with Re w = 0 omitted. The proof uses the returns
directly, so neither W nor the formula for the two terminal densities enters. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Selection.Joint.Laplace

theorem site_chart (hw : sinh (w/2) ≠ 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F w ∧ ∀ᶠ v in 𝓝 w, (F v).re = physicalHeight v := by
  let f := fun v : ℂ => sinh (v/2)
  have hf : AnalyticAt ℂ f w := analyticAt_sinh.comp analyticAt_id.div_const
  have hn : f w ≠ 0 := hw
  have h : f w / f w ∈ slitPlane := by rw [div_self hn]; exact one_mem_slitPlane
  refine ⟨fun v => log (f v / f w) + log (f w), (hf.div_const.clog h).add analyticAt_const,?_⟩
  filter_upwards [hf.continuousAt.eventually_ne hn] with v hv
  rw [add_re,log_re,log_re,norm_div,Real.log_div
    (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hn),sub_add_cancel]
  rfl

theorem correction_chart (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t))
    (hw : w ∈ central c.s) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F w ∧ ∀ᶠ v in 𝓝 w, (F v).re = correction hs b z v := by
  have hd := model_data hs hu
  have ha : DifferentiableOn ℂ (anti (field hs b z)) (band (Real.pi/c.s)) :=
    fun _ hv => (hd.primitive hv).1.differentiableAt.differentiableWithinAt
  have hc : AnalyticAt ℂ Primitive.coordinate w := by unfold Primitive.coordinate; fun_prop
  have h : (c.onStrip w hw.1).strip := ⟨hs.1,hw.2⟩
  exact ⟨anti (field hs b z) ∘ Primitive.coordinate,
    (ha.analyticOnNhd (band_open _) _ (from_central hw)).comp hc,
    (anti_coordinate (b:=b) (z:=z) h hd).2⟩

theorem bulk_chart (hs : c.strip) (hu : uniformBulk b z (Real.cos c.t))
    (hw : w ∈ central c.s) (k : Bool) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F w ∧ ∀ᶠ v in 𝓝 w, (F v).re = bulkPotential hs b z k v := by
  have hn : sinh (w/2) ≠ 0 := (c.onStrip w hw.1).bulk_ne
  obtain ⟨H,hH,he⟩ := site_chart hn
  obtain ⟨J,hJ,hj⟩ := correction_chart hs hu hw
  have hr := returnPrim_analytic hs hu w hw
  cases k
  · refine ⟨fun v => (H v + J v)/2 - returnPrim c b z v/2,
      (hH.add hJ).div_const.sub hr.div_const,?_⟩
    filter_upwards [he,hj] with v hv he
    simp [bulkPotential,returnHeight,hv,he]
  refine ⟨fun v => (H v - J v)/2 - returnPrim c b z v/2,
    (hH.sub hJ).div_const.sub hr.div_const,?_⟩
  filter_upwards [he,hj] with v hv he
  simp [bulkPotential,returnHeight,hv,he]

theorem same_side (hw : w.re ≠ 0) :
    ∀ᶠ v : ℂ in 𝓝 w, decide (0 < v.re) = decide (0 < w.re) := by
  rcases hw.lt_or_gt with h|h
  · filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds h)] with v hv
    simp [not_lt.mpr h.le,not_lt.mpr (show v.re < 0 from hv).le]
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h)] with v hv
  simp [h,show 0 < v.re from hv]

theorem FieldPair.outside {hs : c.strip} (h : FieldPair hs b z ρ)
    (hu : uniformBulk b z (Real.cos c.t)) (hw : w ∈ central c.s) (k : Bool) :
    exp (w + offset c.t k) ∉ (finitePart ρ).support := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨F,hF,he⟩ := bulk_chart hs hu hw k
  let H := fun v => F v + (C (decide (0 < w.re)) : ℂ)
  let U := {v ∈ central c.s | bulkPotential hs b z k v + C (decide (0 < v.re)) = (H v).re}
  have ho : U ∈ 𝓝 w := by
    filter_upwards [(open_central c.s).eventually_mem hw,same_side hw.1,he] with v hv hd hg
    exact ⟨hv,by simp only [H,add_re,ofReal_re,hg,hd]⟩
  apply outside_source (F:=H) ho (hF.add analyticAt_const)
  filter_upwards [hC] with v hv hm
  exact (hv hm.1 k).trans hm.2

theorem FieldPair.no_source {hs : c.strip} (h : FieldPair hs b z ρ)
    (hu : uniformBulk b z (Real.cos c.t)) (k : Bool) :
    finitePart ρ ((fun v => exp (v + offset c.t k)) '' central c.s) = 0 := by
  apply measure_mono_null _ Measure.measure_compl_support
  rintro _ ⟨v,hv,rfl⟩
  exact h.outside hu hv k

theorem FieldPair.no_line {hs : c.strip} (h : FieldPair hs b z ρ)
    (hu : uniformBulk b z (Real.cos c.t)) (k : Bool) :
    finitePart ρ ((fun x : ℝ => exp (x+Real.pi*I + offset c.t k)) '' {x | x ≠ 0}) = 0 := by
  apply measure_mono_null _ (h.no_source hu k)
  rintro _ ⟨x,hx,rfl⟩
  have hs' := c.hs
  refine ⟨x+Real.pi*I,?_,rfl⟩
  have hp : 0 < Real.pi / (c.s:ℝ) := by positivity
  simp [central,show x ≠ 0 from hx,hp]


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.site_chart
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.correction_chart
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.bulk_chart
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.same_side
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.FieldPair.outside
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.FieldPair.no_source
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.FieldPair.no_line
end XXZ.StringsIX.Resonance.Opp.Absolute
end
