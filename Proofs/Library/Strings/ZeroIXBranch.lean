import StringsIX.ZeroIXLog
import StringsIX.CumulIXScale
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

open Complex

theorem real_log {g : ℂ → ℂ} {f : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hg0 : g 0 = 0) (hexp : ∀ x : ℝ, |x| < r → f x = log (exp (g x))) :
    ∀ x : ℝ, |x| < r → f x = g x := by
  have ha : AnalyticOnNhd ℝ (fun x : ℝ => g x) (ball (0:ℝ) r) := by
    intro x hx
    have hc := hg.analyticOnNhd isOpen_ball (x:ℂ) (by simpa [mem_ball] using hx)
    exact (hc.restrictScalars (𝕜:=ℝ)).comp (ofRealCLM.analyticAt x)
  have hz : (0:ℝ) ∈ ball (0:ℝ) r := mem_ball_self hr
  have ht : ContinuousAt (fun x : ℝ => (g x).im) 0 :=
    continuous_im.continuousAt.comp (ha 0 hz).continuousAt
  have he : f =ᶠ[𝓝 (0:ℝ)] fun x : ℝ => g x := by
    have h₀ : (fun x : ℝ => (g x).im) 0 ∈ Set.Ioo (-Real.pi) Real.pi := by
      simp [hg0,Real.pi_pos]
    filter_upwards [ball_mem_nhds (0:ℝ) hr, ht.eventually (isOpen_Ioo.mem_nhds h₀)]
      with x hx hi
    exact (hexp x (by simpa [mem_ball] using hx)).trans (log_exp hi.1 hi.2.le)
  exact fun x hx => (hf.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq ha
    (convex_ball _ _).isPreconnected hz he (show x ∈ ball (0:ℝ) r by
      simpa [mem_ball] using hx)

#print axioms real_log
end XXZ.StringsIX.FiniteDifference
end
