import XXZ.PhaseFourLpTrace
import XXZ.PhaseFourVitali
import XXZ.PhaseFourApplied

/-! Step 70, theorem 1. The actual sequence satisfies a uniform bound
at every finite exponent. Its Lp convergence needs only the fixed-angle
limit almost everywhere. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace XXZ.Step70
open Angles

theorem Lp_of_ae {G : ℝ → ℝ}
    (ha : ∀ᵐ a ∂angles, Tendsto (fun n => Gfinite n a) atTop (𝓝 (G a)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) := by
  let q := p+1
  have hq : q ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ht,by simp⟩
  have hpq : p < q := ENNReal.lt_add_right ht one_ne_zero
  have hne : 8 * (Kp q + 1) ≠ ∞ := by
    have h := Kp_ne (hp.trans hpq.le) hq
    finiteness
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Gfinite_bound (hp.trans hpq.le))
  have hh (n : ℕ) : AEStronglyMeasurable (Gfinite (n+m)) angles :=
    (show Continuous (Gfinite (n+m)) from continuous_iff_continuousAt.mpr
      fun a => (analytic_Gfinite _ _).continuousAt).aestronglyMeasurable
  have h := vitali hp hpq hq hne hh (fun n => hm (n+m) (by omega))
    (g:=G) (ha.mono fun a h => (tendsto_add_atTop_iff_nat m).mpr h)
  exact ⟨h.1,(tendsto_add_atTop_iff_nat m).mp h.2⟩

theorem Lp_G (hl : ThermalLimit G) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) :=
  Lp_of_ae ((ae_restrict_mem measurableSet_Ioo).mono hl) hp ht

end XXZ.Step70

