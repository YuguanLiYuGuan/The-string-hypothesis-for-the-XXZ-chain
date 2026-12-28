import StringsIX.HighestIXReverseThermal

/-! The normalized component of the actual transfer matrix on the
selected analytic line has the odd source term of Proposition 5.6.
Both source derivatives and the required evenness are now proved. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


theorem thermal_odd (hp : c.p.Coprime c.s) (r : ℂ) (hr : orbit c.s (c.eta 0) r ≠ 0)
    {z : ℝ} (a : Branch c z n) (d : Branch c (-z) n) :
    ∀ᶠ b in 𝓝 (0 : Fin n → ℂ), ∀ y : ℂ,
      let u := sitesAt c y b
      HasDerivAt (topValue c a r u b - topValue c d r u b)
       (deriv (lowValue c a r u b) 0-deriv (lowValue c d r u b) 0 -
         2*(-1:ℂ)^(c.p*n)*sinh ((c.s:ℂ)*z/2)*
          (c.s/2 * (cosh (c.s * arg0 c.s (c.eta 0) r) /
             sinh (c.s * arg0 c.s (c.eta 0) r))) * freeValue u) 0 := by
  filter_upwards [odd_derivative c hp r hr a d,recover c r hr a,recover c r hr d,
    Reversal.even (shift_physical c) (shift_nonzero c) z n] with b hb ha hd he y
  apply hb (sitesAt c y b)
  rw [ha y,hd y,show c.s-1=c.s-2+1 by have := c.two_le;omega]
  exact he (c.s-2) y

#print axioms thermal_odd
end XXZ.StringsIX.Highest.Ends
end
