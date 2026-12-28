import StringsIX.SplitIXDerThermal
import StringsIX.OppIXMidIdentity

/-! The horizontal derivative of the common logarithmic norm on the
midline. To pass to the strict-strip limit we use convergence and
nonvanishing at one point only, for the same conditional Gibbs law. -/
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

variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)} {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {M : ℕ} {phaseBit periodic : Bool} {b z ν t a g δ : ℝ}


open XXZ.StringsIX.SplitIX


theorem horizontal_log {A : ℂ → ℂ} {w : ℂ} (ha : DifferentiableAt ℂ A w)
    (hn : A w ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log ‖A (w + x)‖) (logDeriv A w).re 0 := by
  have hh : HasDerivAt (fun u : ℂ => A (w + u)) (deriv A w) ((0:ℝ):ℂ) := by
    simpa only [mul_one,Function.comp_def,ofReal_zero] using
      ha.hasDerivAt.comp_of_eq (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add w) (by simp)
  simpa only [ofReal_zero,add_zero,logDeriv_apply] using
    Segment.Plane.Origin.log_norm (t := 0) hh (by simpa)

theorem same_real {A B : ℂ → ℂ} {w : ℂ}
    (ha : DifferentiableAt ℂ A w) (hb : DifferentiableAt ℂ B w)
    (hn : A w ≠ 0) (hn' : B w ≠ 0)
    (he : ∀ᶠ x : ℝ in 𝓝 0, ‖A (w + x)‖ = ‖B (w + x)‖) (s : ℝ) :
    (scaled s A w).re = (scaled s B w).re := by
  have h : (logDeriv A w).re = (logDeriv B w).re :=
    ((horizontal_log ha hn).congr_of_eventuallyEq
      (f₁ := fun x : ℝ => Real.log ‖B (w+x)‖)
      (he.mono fun _ e => congrArg Real.log e.symm)).unique (horizontal_log hb hn')
  simp only [scaled,Complex.div_ofReal_re,h]

theorem finite_midline {L N : ℕ} {W : Frame L N} {τ : Values L N} {c : Coeff L N}
    (hf : Fixed periodic L N t a g W τ c) (i : Sector L N)
    {w : ℂ} (hw : w.re ≠ 0) (hp : w.im = Line.phase phaseBit) (M : ℕ)
    (h₀ : stripFactor periodic M L t a g (τ i) 0 w ≠ 0)
    (h₁ : stripFactor periodic M L t a g (τ i) 1 w ≠ 0) (s : ℝ) :
    (scaled s (stripFactor periodic M L t a g (τ i) 0) w).re =
    (scaled s (stripFactor periodic M L t a g (τ i) 1) w).re := by
  have h := strip_factors (U := {v : ℂ | v.re ≠ 0}) (fun _ hv => hv)
    (hf.analytic i) periodic M L t a g
  have hu : {v : ℂ | v.re ≠ 0} ∈ 𝓝 w := continuous_re.continuousAt.eventually_ne hw
  refine same_real (h.left.differentiableAt hu) (h.right.differentiableAt hu) h₀ h₁ ?_ s
  have he : ContinuousAt (fun x : ℝ => (w + x).re) 0 := by fun_prop
  filter_upwards [he.eventually_ne (by simpa using hw : (w + ((0:ℝ):ℂ)).re ≠ 0)] with x hx
  exact strip_midline hf i hx (by simpa using hp : (w+x).im = Line.phase phaseBit) M

theorem midline (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hu : uniformBulk b z (Real.cos t))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z)
    {w : ℂ} (hw : w ∈ Twisted.domain phaseBit δ) (hw' : w.im = Line.phase phaseBit) :
    (dLimit M (interior_of_strip hp) b z w).re = 0 := by
  have ht' := thermal ht' h hm hp hd hu hν hν' ht hz
  have ha := ht'.limitA.tendsto_at hw
  have hb := ht'.limitB.tendsto_at hw
  have he := ht'.regular {w} (singleton_subset_iff.mpr hw) isCompact_singleton
  let d := dLimit M (interior_of_strip hp) b z w
  let G := logDeriv (stripBulk M t) w
  have heq : (G/2-d).re = (G/2+d).re := by
    apply tendsto_nhds_unique_of_eventuallyEq (Complex.continuous_re.continuousAt.tendsto.comp ha)
      (Complex.continuous_re.continuousAt.tendsto.comp hb)
    filter_upwards [he] with j hj
    obtain ⟨_,h₀,h₁⟩ := hj w (mem_singleton w)
    exact finite_midline (h j.1) j.2 hw.1 hw' M h₀ h₁ _
  rw [sub_re,add_re] at heq
  change d.re = 0
  linarith


#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.horizontal_log
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.same_real
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.finite_midline
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.midline
end XXZ.StringsIX.Resonance.Opp.Primitive
end
