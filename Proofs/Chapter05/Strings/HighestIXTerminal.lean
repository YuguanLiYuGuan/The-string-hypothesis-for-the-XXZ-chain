import StringsIX.HighestIXTotal
import StringsIX.HighestIXCharge

/-! The terminal fusion relation with a varying highest weight.
The normalizing orbit is independent of the variation. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


def upper (r : ℂ) (u : Sites n → ℂ) (w : Vec c n) (i : Space c n)
    (z : ℝ) (e : ℂ) := raw c e (base c r e) u w i z c.s / orbit c.s (c.eta 0) r

def innerTrace (r : ℂ) (u : Sites n → ℂ) (w : Vec c n) (i : Space c n)
    (z : ℝ) (e : ℂ) :=
  raw c e (base c r e + c.eta 0) (fun l => u l + c.eta 0) w i z (c.s-2) /
    orbit (c.s-2) (c.eta 0) r

theorem closure (hp : c.p.Coprime c.s) (r : ℂ) (hr : orbit c.s (c.eta 0) r ≠ 0)
    (u : Sites n → ℂ) {w : Vec c n} (hw : sector c w) (i : Space c n) (z : ℝ)
    (e : ℂ) :
    upper c r u w i z e = Terminal.rhs c.s (c.eta 0) r ((c.s:ℂ)*z/2)
        ((-1:ℂ)^(c.p*n)) (freeValue u*w i) (quotient c r) (innerTrace c r u w i z) e := by
  rw [upper,raw_sum c hp _ _ u hw i z,up_orbit,down_orbit,
    Terminal.rhs,innerTrace,XXZ.StringsIX.Terminal.ratio,add_div]
  apply congrArg₂ (fun a b : ℂ => a+b)
  · rw [mul_div_right_comm,normalized c r e hr]
    ring
  field_simp

theorem branch_closure (hp : c.p.Coprime c.s) (r : ℂ) (hr : orbit c.s (c.eta 0) r ≠ 0)
    {z : ℝ} (a : Branch c z n) :
    ∀ᶠ p in 𝓝 (0 : Param n), ∀ (u : Sites n → ℂ) (i : Space c n),
      upper c r u (a.line p) i z p.1 =
        Terminal.rhs c.s (c.eta 0) r ((c.s:ℂ)*z/2) ((-1:ℂ)^(c.p*n))
          (freeValue u*a.line p i) (quotient c r) (innerTrace c r u (a.line p) i z) p.1 := by
  filter_upwards [a.sector] with p h u i
  exact closure c hp r hr u h i z p.1

#print axioms closure
#print axioms branch_closure
end XXZ.StringsIX.Highest.Ends
end
