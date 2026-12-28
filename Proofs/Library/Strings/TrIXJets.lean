import StringsIX.TrIXConvergence

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}

variable {b : ℝ} {U : Set ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}

/-- Restricting to real temperatures commutes with fixed-order derivatives
of the thermodynamic limit. All derivatives here remain complex valued. -/
theorem jets (ho : IsOpen U) (hb : (b:ℂ) ∈ U)
    (h : TendstoLocallyUniformlyOn F g atTop U)
    (hf : ∀ n, DifferentiableOn ℂ (F n) U)
    {A : ℕ → ℝ → ℂ} {G : ℝ → ℂ}
    (ha : ∀ n, A n =ᶠ[𝓝 b] fun x : ℝ => F n x)
    (hg : G =ᶠ[𝓝 b] fun x : ℝ => g x) (m : ℕ) :
    Tendsto (fun n => iteratedDeriv m (A n) b) atTop (𝓝 (iteratedDeriv m G b)) := by
  induction m generalizing A G F g with
  | zero =>
    simp only [iteratedDeriv_zero,hg.eq_of_nhds]
    exact (h.tendsto_at hb).congr (fun n => (ha n).eq_of_nhds.symm)
  | succ m ih =>
    simp only [iteratedDeriv_succ']
    have he {u : ℝ → ℂ} {v : ℂ → ℂ} (hu : u =ᶠ[𝓝 b] fun x : ℝ => v x)
        (hv : DifferentiableOn ℂ v U) : deriv u =ᶠ[𝓝 b] fun x : ℝ => deriv v x := by
      filter_upwards [eventually_eventually_nhds.mpr hu,
        (Complex.continuous_ofReal.tendsto b) (ho.mem_nhds hb)] with x hx ht
      change u =ᶠ[𝓝 x] fun y : ℝ => v y at hx
      exact hx.deriv_eq.trans (hv.differentiableAt (ho.mem_nhds ht)).hasDerivAt.comp_ofReal.deriv
    refine ih (h.deriv (Eventually.of_forall hf) ho) ?_
      (fun n => he (ha n) (hf n)) (he hg (h.differentiableOn (Eventually.of_forall hf) ho))
    intro n x hx
    exact (hf n |>.analyticAt (ho.mem_nhds hx)).deriv.differentiableAt.differentiableWithinAt

#print axioms jets
end XXZ.StringsIX.TraceLimit
end
