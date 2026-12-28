import StringsIX.HighestIXDTemp

/-! Odd derivative at every sufficiently small vector of temperatures.
Only equality of the two unperturbed interior components is used. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


theorem low_diff {z : ℝ} (a : Branch c z n) :
    ∀ᶠ b in 𝓝 (0 : Fin n → ℂ), ∀ (r : ℂ) (u : Sites n → ℂ),
    DifferentiableAt ℂ (lowValue c a r u b) 0 := by
  have f : Tendsto (fun b : Fin n → ℂ => ((0:ℂ),b)) (𝓝 0) (𝓝 (0:Param n)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [f.eventually a.regular.eventually_analyticAt] with b h r u
  have hd (i : Space c n) : DifferentiableAt ℂ (fun e => a.line (e,b) i) 0 := by
    have hl := (analyticAt_pi_iff.mp h) i
    have hi : DifferentiableAt ℂ (fun e : ℂ => (e,b)) 0 := by fun_prop
    exact hl.differentiableAt.comp (0:ℂ) hi
  unfold lowValue innerTrace
  apply DifferentiableAt.div_const
  exact raw_diff c _ _ (fun e => a.line (e,b)) hd (fun e => base c r e + c.eta 0)
    (by unfold base;fun_prop) _ _

theorem odd_derivative (hp : c.p.Coprime c.s) (r : ℂ) (hr : orbit c.s (c.eta 0) r ≠ 0)
    {z : ℝ} (a : Branch c z n) (d : Branch c (-z) n) :
    ∀ᶠ b in 𝓝 (0 : Fin n → ℂ), ∀ u : Sites n → ℂ,
      lowValue c a r u b 0 = lowValue c d r u b 0 →
      HasDerivAt (topValue c a r u b - topValue c d r u b)
       (deriv (lowValue c a r u b) 0-deriv (lowValue c d r u b) 0 -
         2*(-1:ℂ)^(c.p*n)*sinh ((c.s:ℂ)*z/2)*
          (c.s/2 * (cosh (c.s * arg0 c.s (c.eta 0) r) /
             sinh (c.s * arg0 c.s (c.eta 0) r))) * freeValue u) 0 := by
  filter_upwards [odd c hp r hr a d,low_diff c a,low_diff c d] with b h ha hd u
  exact h u _ _ (ha r u).hasDerivAt (hd r u).hasDerivAt

#print axioms low_diff
#print axioms odd_derivative
end XXZ.StringsIX.Highest.Ends
end
