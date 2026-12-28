import StringsIX.SelectIntegral
import StringsIX.SelectPotential
import StringsIX.SelectAlmost

/-! Use the finite root measures in the reflection argument. The
integral agrees with a normalized logarithm off a single null set
for a whole countable family. The limit below is conditional on
local convergence of the potentials, not on spectral simplicity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory Metric
open scoped ENNReal

variable {ι : Type} [Countable ι] {L M d : ι → ℕ}
  {G : ι → ℂ → Point → ℝ} {μ : ι → Measure Point} {f : ι → ℂ → ℂ}

theorem ae_integral_log (h : ∀ i, PotentialIdentity (L i) (M i) (d i) (f i) (G i) (μ i))
    (ha : ∀ i z, AnalyticAt ℂ (f i) z) (hn : ∀ i, f i ≠ 0) :
    ∃ C : ι → ℝ, ∀ᵐ z ∂volume, ∀ i,
      (∫ y, G i z y ∂μ i) = ((d i:ℝ)*L i)⁻¹ * Real.log ‖f i z‖ + C i := by
  choose C hc using fun i => (h i).2.2
  refine ⟨C,ae_all_iff.mpr fun i => ?_⟩
  filter_upwards [ae_shift_of_entire volume (ha i) (hn i) 0] with z hz
  exact hc i z (by rwa [add_zero] at hz)

theorem integral_limit {length sector rows : ℕ → ℕ} {K : ℕ → ℂ → Point → ℝ}
    {ν : ℕ → Measure Point} {D : ∀ n, Q.Equation (Fin (sector n + 1))}
    {c : ∀ n, Fin (sector n + 1) → ℂ}
    (h : ∀ n, PotentialIdentity (length n) (sector n) (rows n) ((D n).eval (c n)) (K n) (ν n))
    (hr : ∀ n, (D n).RealSolution (c n))
    (ha : ∀ n z, AnalyticAt ℂ ((D n).eval (c n)) z)
    {V : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hl : ∀ r : ℕ, Tendsto (fun n => eLpNorm
      ((fun z => ∫ y, K n z y ∂ν n) - V) p (volume.restrict (closedBall 0 r))) atTop (𝓝 0)) :
    ∀ᵐ z ∂volume, V (conj z) = V z := by
  obtain ⟨C,hC⟩ := ae_integral_log h ha (fun n => (hr n).1)
  let v (n : ℕ) (z : ℂ) := ((rows n:ℝ)*length n)⁻¹ * Real.log ‖(D n).eval (c n) z‖ + C n
  apply reflect_limit (v:=v)
  · intro n z
    unfold v
    rw [(hr n).2.2,Complex.norm_conj]
  intro r
  have hi : TendstoInMeasure (volume.restrict (closedBall 0 r))
      (fun n z => ∫ y, K n z y ∂ν n) atTop V :=
    tendstoInMeasure_of_tendsto_eLpNorm hp (hl r)
  refine hi.congr_left fun n => ?_
  exact (ae_all_iff.mp hC n).filter_mono ae_restrict_le

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ae_integral_log
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.integral_limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
