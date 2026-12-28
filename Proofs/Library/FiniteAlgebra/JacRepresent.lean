import XXZ.PhaseThreeChartRead
import XXZ.PhaseThreeChartPunctured

/-! Step 61 count §§5.3–6. The branch is recorded in the original
coordinates after undoing the scaling on the second polynomial.
At the exceptional angle the label is read in the analytic chart. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.Step61.Chart.Jac
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary Nearby
variable {n m k : ℕ}

def recovered (w : Normal n m k 0) (d : ℕ) (a : ℂ → Param n m k 0)
    (z : ℂ) : Values n 0 :=
  unscaled n (δ m z)⁻¹ (baseRaw w d (z,scaleParam (δ m z) (a z)))

def Represents (m d : ℕ) {y : Limit.Point n} (b : Glue.Label m d 0 y)
    (f : ℂ → Values n 0) : Prop :=
  ∃ (w : Normal n m b.1.val 0) (a : ℂ → Param n m b.1.val 0),
    AnalyticAt ℂ a (angle d m) ∧
    monic (a (angle d m)).1 = Glue.core m b.1.val b.2.1.val ∧
    (a (angle d m)).2.1 = b.2.2.val ∧
    (∀ᶠ z in 𝓝 (angle d m), output w d (z,a z) = target y) ∧
    f = recovered w d a

end XXZ.Step61.Chart.Jac
