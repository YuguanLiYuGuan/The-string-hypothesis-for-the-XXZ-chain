import StringsIX.SelectResonance
import StringsIX.ResonanceBasis
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! At a real angle the selected frame and polynomial coefficients
are real analytic. Extend each of the finitely many coordinates
holomorphically. The arc used to check matrix identities has
κ = 2si(r-t) at the real angle r. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 650000

theorem extend_scalar {f : ℝ → ℂ} {t : ℝ} (h : AnalyticAt ℝ f t) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (t:ℂ) ∧ ∀ᶠ r : ℝ in 𝓝 t, g (r:ℂ) = f r := by
  obtain ⟨p,hp⟩ := h
  let g := fun z : ℂ => ∑' n, (z-t)^n * p.coeff n
  refine ⟨g,?_,?_⟩
  · refine ⟨FormalMultilinearSeries.ofScalars ℂ p.coeff,hasFPowerSeriesAt_iff'.mpr ?_⟩
    obtain ⟨R,hR⟩ := hp
    have hr : 0 < p.radius := hR.r_pos.trans_le hR.r_le
    have ht : Tendsto (fun z : ℂ => ‖z-t‖) (𝓝 (t:ℂ)) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ => ‖z-(t:ℂ)‖) := by fun_prop
      simpa only [sub_self,norm_zero] using hc.tendsto (t:ℂ)
    filter_upwards [ht.eventually (Metric.eball_mem_nhds (0:ℝ) hr)] with z hz
    have hs : Summable (fun n => (z-t)^n * p.coeff n) := by
      apply Summable.of_norm
      simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,norm_smul,norm_pow,norm_norm,
        norm_mul] using p.summable_norm_apply hz
    simpa only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul] using hs.hasSum
  filter_upwards [hasFPowerSeriesAt_iff'.mp hp] with r hr
  simpa only [g,Complex.real_smul,ofReal_pow,ofReal_sub] using hr.tsum_eq

/-- The finite parameters of the angle variation. The proof requires
only s t = pπ and sinh(it) ≠ 0, without assuming a primitive period. -/
structure Model where
  per : Bool
  L : ℕ
  N : ℕ
  p : ℕ
  s : ℕ
  t : ℝ
  b : ℝ
  d : ℝ
  w : ℂ
  hs : 0 < s
  hp : (s:ℝ)*t = p*Real.pi
  hn : sinh (I*t) ≠ 0
  hw : w.re ≠ 0

namespace Model
variable (c : Model)

abbrev Site := Sector c.L c.N
def arc (r : ℝ) : ℂ := 2*c.s*I*((r:ℂ)-c.t)
def angle (κ : ℂ) := (c.t:ℂ) + κ/(2*c.s*I)
def eta (κ : ℂ) := I*c.t + κ/(2*c.s)
def u (z : ℂ × ℂ) (j : ℕ) := (c.w + z.2)/2 + j*c.eta z.1

theorem den : (2:ℂ)*c.s ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast c.hs.ne')
theorem arc_zero : c.arc c.t = 0 := by simp [arc]
theorem angle_zero : c.angle 0 = c.t := by simp [angle]
theorem eta_zero : c.eta 0 = I*c.t := by simp [eta]
theorem angle_arc (r : ℝ) : c.angle (c.arc r) = (r:ℂ) := by
  rw [angle,arc,mul_div_cancel_left₀ _ (mul_ne_zero c.den I_ne_zero),add_sub_cancel]
theorem eta_arc (r : ℝ) : c.eta (c.arc r) = I*r := by
  rw [eta,arc,mul_assoc,mul_div_cancel_left₀ _ c.den]
  ring

theorem arc_tendsto : Tendsto c.arc (𝓝 c.t) (𝓝 (0:ℂ)) := by
  have hc : Continuous c.arc := by unfold arc; fun_prop
  simpa only [arc_zero] using (hc.tendsto c.t)

theorem arc_punctured : Tendsto c.arc (𝓝[≠] c.t) (𝓝[≠] (0:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨c.arc_tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_ne_zero (mul_ne_zero c.den I_ne_zero) (sub_ne_zero.mpr (Complex.ofReal_injective.ne hr))

theorem extend {f : ℝ → ℂ} (h : AnalyticAt ℝ f c.t) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ r in 𝓝 c.t, g (c.arc r) = f r := by
  obtain ⟨g,hg,he⟩ := extend_scalar h
  refine ⟨g ∘ c.angle,?_,?_⟩
  · have ha : AnalyticAt ℂ c.angle 0 := by unfold angle; fun_prop
    exact (show AnalyticAt ℂ g (c.angle 0) by rwa [angle_zero]).comp ha
  simpa only [Function.comp_apply,angle_arc] using he

theorem identity {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ᶠ r in 𝓝 c.t, f (c.arc r) = g (c.arc r)) :
    ∀ᶠ z in 𝓝 (0:ℂ), f z = g z := by
  refine (hf.frequently_eq_iff_eventually_eq hg).mp ?_
  intro hn
  obtain ⟨r,he,hne⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s:={c.t}ᶜ))).and
    (c.arc_punctured.eventually hn)).exists
  exact hne he

#print axioms XXZ.StringsIX.Resonance.extend_scalar
#print axioms XXZ.StringsIX.Resonance.Model.extend
#print axioms XXZ.StringsIX.Resonance.Model.identity
end Model
end XXZ.StringsIX.Resonance
end
