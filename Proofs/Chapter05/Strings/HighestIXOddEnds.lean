import StringsIX.HighestIXValues

/-! Derivative of the odd part in the terminal relation. This uses the
actual analytic eigenvectors of the fundamental column. It does not
assert diagonalization of the other fused operators. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


theorem odd (hp : c.p.Coprime c.s) (r : ℂ) (hr : orbit c.s (c.eta 0) r ≠ 0)
    {z : ℝ} (a : Branch c z n) (d : Branch c (-z) n) :
    ∀ᶠ b in 𝓝 (0 : Fin n → ℂ), ∀ (u : Sites n → ℂ) (t v : ℂ),
      HasDerivAt (lowValue c a r u b) t 0 → HasDerivAt (lowValue c d r u b) v 0 →
      lowValue c a r u b 0 = lowValue c d r u b 0 →
      HasDerivAt (topValue c a r u b - topValue c d r u b)
       (t-v - 2*(-1:ℂ)^(c.p*n)*sinh ((c.s:ℂ)*z/2)*
          (c.s/2 * (cosh (c.s * arg0 c.s (c.eta 0) r) /
             sinh (c.s * arg0 c.s (c.eta 0) r))) * freeValue u) 0 := by
  have ho := primitive_eta c hp
  obtain ⟨hq,hq'⟩ := quotient_reg c r hr
  filter_upwards [values c hp r hr a,values c hp r hr d] with b ha hd
  intro u t v ht hv he
  have h := Terminal.odd_closure c.hs ho r ((c.s:ℂ)*z/2) ((-1:ℂ)^(c.p*n))
      (freeValue u) hq'.hasDerivAt hq ht hv he
  rw [Terminal.log_deriv c.hs ho r] at h
  apply h.congr_of_eventuallyEq
  have hs := hd u
  rw [Complex.ofReal_neg,mul_neg,neg_div] at hs
  exact (ha u).sub hs

#print axioms odd
end XXZ.StringsIX.Highest.Ends
end
