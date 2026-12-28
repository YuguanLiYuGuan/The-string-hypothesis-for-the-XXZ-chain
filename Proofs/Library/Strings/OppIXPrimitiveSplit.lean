import StringsIX.OppIXPrimitiveEdge

/-! Derivatives of the two real logarithmic limits and of the correction
I_D. The vertical derivative on the midline gives the signed edge term. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Spin.MetricForm Spin.MetricForm.Line
open Reorder Reorder.Fusion Reorder.Fusion.Selection WithLp Q.Generic
open Resonance.Model Resonance.Opp.General

open XXZ.StringsIX.SplitIX InnerProductSpace
open scoped ComplexConjugate

variable {M : ℕ} {t δ : ℝ} {phaseBit : Bool} {w : ℂ} {F : ℂ → ℂ}

theorem edge_direction (hw : w.re ≠ 0) (M : ℕ) (t : ℝ) (phaseBit : Bool) (j : ℕ) :
    Direction (edge M t phaseBit j) (logDeriv (site M t phaseBit j) w) w :=
  log_direction (site_analytic M t phaseBit j w).differentiableAt (site_ne hw M t phaseBit j)

theorem sum_direction (hw : w.re ≠ 0) (M : ℕ) (t : ℝ) (phaseBit : Bool) :
    Direction (height (stripBulk M t ∘ shift (Line.phase phaseBit)))
      (logDeriv (stripBulk M t) (shift (Line.phase phaseBit) w)) w := by
  have he : (shift (Line.phase phaseBit) w).re ≠ 0 := by simpa [shift] using hw
  exact shifted_log
    (((bulk_analytic _ _ _).differentiableAt).comp _
      (start_derivative M t _).differentiableAt)
    (bulk_ne (strip_off he M t) (M+1) t)

theorem integrated_direction (hf : Data δ F) (hw : w ∈ band δ) (M : ℕ) (t : ℝ)
    (phaseBit : Bool) :
    Direction (integrated M t phaseBit F)
      ((logDeriv (site M t phaseBit (M+2)) w - logDeriv (site M t phaseBit 0) w)/2 - F w) w := by
  rw [sub_eq_add_neg _ (F w)]
  exact ((edge_direction hw.1 M t phaseBit (M+2)).sub
    (edge_direction hw.1 M t phaseBit 0)).half.add (hf.profile hw)

theorem limit_directions (hf : Data δ F) (hw : w ∈ band δ)
    (M : ℕ) (t : ℝ) (phaseBit : Bool) :
    let G := logDeriv (stripBulk M t) (shift (Line.phase phaseBit) w)
    let J := integrated M t phaseBit F
    Direction (fun v => edge M t phaseBit 0 v + J v) (G/2-F w) w ∧
    Direction (fun v => edge M t phaseBit (M+2) v - J v) (G/2+F w) w := by
  intro G J
  have hs := (sum_direction hw.1 M t phaseBit).half
  have hu : ∀ᶠ v in 𝓝 w, v.re ≠ 0 := continuous_re.continuousAt.eventually_ne hw.1
  constructor
  · rw [sub_eq_add_neg]
    refine (hs.add (hf.profile hw)).congr ?_
    filter_upwards [hu] with v hv
    dsimp only [J,integrated]
    rw [edge_sum hv]
    ring
  rw [← sub_neg_eq_add]
  refine (hs.sub (hf.profile hw)).congr ?_
  filter_upwards [hu] with v hv
  dsimp only [J,integrated]
  rw [edge_sum hv]
  ring

theorem limit_gradients (hf : Data δ F) (hw : w ∈ band δ)
    (M : ℕ) (t : ℝ) (phaseBit : Bool) :
    let G := logDeriv (stripBulk M t) (shift (Line.phase phaseBit) w)
    let J := integrated M t phaseBit F
    XXZ.StringsIX.Odd.grad (fun v => edge M t phaseBit 0 v + J v) w = G/2 - F w ∧
    XXZ.StringsIX.Odd.grad (fun v => edge M t phaseBit (M+2) v - J v) w = G/2 + F w := by
  obtain ⟨h₀,h₁⟩ := limit_directions hf hw M t phaseBit
  exact ⟨h₀.gradient,h₁.gradient⟩

theorem edge_normal {x : ℝ} (hx : x ≠ 0) (M : ℕ) (t : ℝ) (phaseBit : Bool) :
    HasDerivAt (fun y : ℝ => edge M t phaseBit 0 (x+y*I))
      (logDeriv (site M t phaseBit (M+2)) x).im 0 := by
  have h := (edge_direction (show (x:ℂ).re ≠ 0 from hx) M t phaseBit (M+2)).vertical
  have h' := h.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have hs : HasDerivAt (fun y : ℝ => edge M t phaseBit (M+2) (x+(-y:ℝ)*I))
      (logDeriv (site M t phaseBit (M+2)) x).im 0 := by
    simpa only [Function.comp_def,Pi.neg_apply,neg_mul_neg,mul_one] using h'
  refine hs.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro y
  symm
  simpa only [map_add,map_mul,conj_I,conj_ofReal,mul_neg,neg_mul,ofReal_neg] using
    edge_reflect M t phaseBit (x+y*I)

theorem integrated_normal (hf : Data δ F) {x : ℝ} (hx : (x:ℂ) ∈ band δ)
    (M : ℕ) (t : ℝ) (phaseBit : Bool) :
    HasDerivAt (fun y : ℝ => integrated M t phaseBit F (x+y*I))
      ((F x).im - (logDeriv (site M t phaseBit (M+2)) x).im) 0 := by
  have h₀ := edge_normal (show x ≠ 0 from hx.1) M t phaseBit
  have h₁ := (edge_direction hx.1 M t phaseBit (M+2)).vertical
  let d := (logDeriv (site M t phaseBit (M+2)) x).im
  rw [show (F x).im - d = (-d - d) / 2 + (F x).im by ring]
  exact ((h₁.sub h₀).div_const 2).add (hf.vertical hx)

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.edge_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.sum_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.integrated_direction
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.limit_directions
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.limit_gradients
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.edge_normal
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.integrated_normal
end XXZ.StringsIX.Resonance.Opp.Primitive
end
