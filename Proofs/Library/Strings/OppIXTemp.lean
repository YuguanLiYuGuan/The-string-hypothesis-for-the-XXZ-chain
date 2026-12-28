import StringsIX.OppIXTempCaps
import StringsIX.OppIXVarLimitFieldShift

/-! Joint continuity in the spectral parameter, inverse temperature and
field at a strict point. Schwarz's estimate is uniform in all finite
Gibbs states. For each fixed spectral point the approximation error
in OppIXTempCaps is uniform in the two real parameters locally. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open Gibbs Gibbs.Bond Gibbs.Centered
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 570000
variable {M n : ℕ} {η u : ℂ} {hp : Interior M η} {c : Model} {Δ z : ℝ}
open Step61.Site.Fusion.Spin.MetricForm.Line
open AnnalsGibbs.Inversion
open Complex (I)
variable {phaseBit : Bool} {b w t x y B K δ : ℝ} {v : ℂ}

theorem centre_temp_window (hp : Interior (M+1) (anisotropy t))
    (hc : BergamaschiChen (linkTemperature b z Δ)) (hv : v ∈ window (M+1) phaseBit t) :
    ContinuousAt (fun p : ℂ × ℝ × ℝ =>
      centre hp (parameter (M+1) phaseBit t p.1) p.2.1 Δ p.2.2) (v,b,z) := by
  obtain ⟨_,_,_,h⟩ := strict_caps_temp b z Δ hv.2 hv.1 hp
  have hg := window_scalar hv
  rw [← parameter_eq] at h
  have hb := centre_temp hc h hg
  obtain ⟨L,hL⟩ := spectral_modulus hp hv
  have h₁ : ContinuousAt (fun p : ℂ × ℝ × ℝ => L * dist p.1 v) (v,b,z) := by fun_prop
  have h₂ := hb.comp (x:=(v,b,z)) continuousAt_snd
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  have ha : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (v,b,z), L * dist p.1 v < ε/2 :=
    h₁.eventually (gt_mem_nhds (by simp; positivity))
  filter_upwards [ha,continuousAt_fst.eventually hL,continuousAt_snd.eventually (temp_uniformBulk hc),
    Metric.tendsto_nhds.mp h₂.tendsto (ε/2) (by positivity)] with p h₃ h₄ h₅ h₆
  refine (dist_triangle _ (centre hp (parameter (M+1) phaseBit t v) p.2.1 Δ p.2.2) _).trans_lt ?_
  exact (add_lt_add (((h₄ p.2.1 p.2.2 Δ).2 h₅).trans_lt h₃) h₆).trans_eq (add_halves ε)

theorem centre_temp_joint (hp : Interior (M+1) (anisotropy t))
    (hc : BergamaschiChen (linkTemperature b z Δ)) (hv : v ∈ window (M+1) phaseBit t) :
    ContinuousAt (fun q : ℂ × ℝ × ℝ => centre hp q.1 q.2.1 Δ q.2.2)
      (parameter (M+1) phaseBit t v,b,z) := by
  let p := parameter (M+1) phaseBit t
  let g := fun q : ℂ × ℝ × ℝ => (2 * (q.1 - p v) + v,q.2)
  have hg : Continuous g := by unfold g; fun_prop
  have he (q : ℂ × ℝ × ℝ) : p (g q).1 = q.1 := by
    unfold g p parameter
    dsimp only
    ring
  have hi : g (p v,b,z) = (v,b,z) := by simp [g]
  have hh := centre_temp_window hp hc hv
  rw [← hi] at hh
  have h := hh.comp (x:=(p v,b,z)) hg.continuousAt
  change ContinuousAt (fun q : ℂ × ℝ × ℝ => centre hp (p (g q).1) q.2.1 Δ q.2.2) (p v,b,z) at h
  simpa only [he] using h

theorem centre_temp_strict (hp : Interior (M+1) (anisotropy t))
    (hc : BergamaschiChen (linkTemperature b z Δ))
    (ha : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0) :
    ContinuousAt (fun q : ℂ × ℝ × ℝ => centre hp q.1 q.2.1 Δ q.2.2)
      (point (M+1) phaseBit t x y,b,z) := by
  have h : (⟨x,y⟩ : ℂ) ∈ window (M+1) phaseBit t := ⟨hx,ha⟩
  simpa only [parameter_eq] using centre_temp_joint hp hc h

/-- The physical XXZ anisotropy. Here the cited bound on the difference
of prefix states is stated directly in trace norm. -/
theorem centre_temperature (hp : Interior (M+1) (anisotropy t))
    (hc : SpinChainBounds (linkTemperature b z (Real.cos t)))
    (ha : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0) :
    ContinuousAt (fun q : ℂ × ℝ × ℝ => centre hp q.1 q.2.1 (Real.cos t) q.2.2)
      (point (M+1) phaseBit t x y,b,z) :=
  centre_temp_strict hp hc.to_expectations ha hx

theorem centre_temp_period (hg : Spin.scalar M η u ≠ 0) (q : ℕ)
    (hc : ContinuousAt (fun a : ℂ × ℝ × ℝ => centre hp a.1 a.2.1 Δ a.2.2) (u,b,z)) :
    ContinuousAt (fun a : ℂ × ℝ × ℝ => centre hp a.1 a.2.1 Δ a.2.2)
      (u+q*(Real.pi:ℂ)*I,b,z) := by
  let T := q*(Real.pi:ℂ)*I
  let x : ℂ × ℝ × ℝ := (u+T,b,z)
  let g (a : ℂ × ℝ × ℝ) := (a.1-T,a.2)
  have h : g x = (u,b,z) := by simp [g,x]
  have hG : Continuous (fun a : ℂ × ℝ × ℝ => Spin.scalar M η (g a).1) := by
    unfold Spin.scalar Spin.S g
    fun_prop
  have hu : Spin.scalar M η (g x).1 ≠ 0 := by rwa [h]
  rw [← h] at hc
  have H : Continuous g := by unfold g; fun_prop
  refine (hc.comp (x:=x) H.continuousAt).congr ?_
  filter_upwards [(hG.continuousAt (x:=x)).eventually_ne hu] with a ha
  have he := congrFun (centre_period hp ha q a.2.1 Δ) a.2.2
  change centre hp (a.1-T) a.2.1 Δ a.2.2 = centre hp a.1 a.2.1 Δ a.2.2
  change centre hp (a.1-T+T) a.2.1 Δ a.2.2 = centre hp (a.1-T) a.2.1 Δ a.2.2 at he
  rwa [sub_add_cancel,eq_comm] at he

theorem centre_temp_model (hp : Interior (c.s-1) (anisotropy c.t)) (h : c.strip)
    (hc : BergamaschiChen (linkTemperature b z Δ)) :
    ContinuousAt (fun a : ℂ × ℝ × ℝ => centre hp a.1 a.2.1 Δ a.2.2) (c.w/2,b,z) := by
  obtain ⟨q,hq⟩ := c.shift_arg
  rw [hq]
  have hm : c.s-1 = c.s-2+1 := by have := c.two_le; omega
  generalize c.s-1 = m at hm hp ⊢
  subst m
  have hg := scalar_ne_point (c.s-2+1) (Gauge.pick c.p) c.t (c.w.im-Real.pi) c.hw
  exact centre_temp_period hg q (centre_temp_strict hp hc h.angle c.hw)

#print axioms XXZ.StringsIX.Resonance.Opp.centre_temp_window
#print axioms XXZ.StringsIX.Resonance.Opp.centre_temp_joint
#print axioms XXZ.StringsIX.Resonance.Opp.centre_temp_strict
#print axioms XXZ.StringsIX.Resonance.Opp.centre_temperature
#print axioms XXZ.StringsIX.Resonance.Opp.centre_temp_period
#print axioms XXZ.StringsIX.Resonance.Opp.centre_temp_model
end XXZ.StringsIX.Resonance.Opp
end
