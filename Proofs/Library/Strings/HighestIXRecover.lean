import StringsIX.HighestIXNoSource

/-! The unperturbed interior value is the usual thermal eigenvalue
at height s-2 with its original normalization. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


def sitesAt (y : ℂ) (b : Fin n → ℂ) : Sites n → ℂ :=
  shifted (weights c) (ColumnTrace.shift (weights c) b) c.s y

def ordinary (n : ℕ) (z : ℝ) := thermal (shift_physical c) (shift_nonzero c) z n

theorem recover (r : ℂ) (hr : orbit c.s (c.eta 0) r ≠ 0)
    {z : ℝ} (a : Branch c z n) :
    ∀ᶠ b in 𝓝 (0 : Fin n → ℂ), ∀ y : ℂ,
      lowValue c a r (sitesAt c y b) b 0 = (ordinary c n z).q (c.s-1) y b := by
  have hx : (ordinary c n z).x = Singlet.canonical n :=
    (thermal_spec (shift_physical c) (shift_nonzero c) z n).1
  filter_upwards [a.agree] with b hb y
  change a.top b = (ordinary c n z).w b at hb
  rw [low_zero c r hr,sitesAt,interior_argument,hb,show c.s-1=c.s-2+1 by
    have := c.two_le;omega]
  rw [ColumnTrace.Branch.q, Frame.succ]
  change _ = ColumnTrace.column (weights c) z (ColumnTrace.shift (weights c) b)
    (pairs n) (c.s-2) y ((ordinary c n z).w b) (ordinary c n z).x
  rw [hx,ColumnTrace.column,shift_eta,show (weights c).s = sinh from rfl]

#print axioms recover
end XXZ.StringsIX.Highest.Ends
end
