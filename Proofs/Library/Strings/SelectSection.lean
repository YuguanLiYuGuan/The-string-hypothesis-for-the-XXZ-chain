import StringsIX.SelectMeasurable
import StringsIX.SelectLocal
import StringsIX.SelectRegular
import StringsIX.SelectReflection

/-! Local convergence of the actual finite potentials on observation
disks, followed by the reflection identity for the scalar limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000

open Complex Metric
open scoped ComplexConjugate
open scoped ENNReal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}

variable {μ : ℕ → Measure Point} {ν : FiniteMeasure (OnePoint ℂ)}
    {K : ℂ → Point → ℝ}

def limitPotential (ν : FiniteMeasure (OnePoint ℂ)) (K : ℂ → Point → ℝ) (w : ℂ) : ℝ :=
  ∫ z, K w (chart z) ∂(ν : Measure (OnePoint ℂ))

theorem potential_limit (hm : ∀ n, IsFiniteMeasure (μ n))
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν))
    {u : ℕ → ℂ} {a : ℂ} (hu : Tendsto u atTop (𝓝 a))
    (hk : JointlyMeasurable K) {F : ℂ → OnePoint ℂ → Lp ℝ p (window R)}
    (h : Represents R K F) (hF : Continuous (Function.uncurry F)) :
    Tendsto (fun n => eLpNorm
      ((fun w => ∫ x, K (w+u n) x ∂μ n) -
       (fun w => limitPotential ν K (w+a))) p (window R)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (window R) := window_finite R
  have ht := local_kernel_limit hw hu (fun b z w => K (w+b) (chart z)) hk.translated F hF h
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  have he : (fun w => ∫ z, K (w+u n) (chart z) ∂(onSphere (μ n) (hm n) : Measure (OnePoint ℂ))) =
      (fun w => ∫ x, K (w+u n) x ∂μ n) := funext fun w => sphere_integral (hm n) (K (w+u n))
  exact congrArg (fun f : ℂ → ℝ => eLpNorm (f - (fun w => limitPotential ν K (w+a))) p
    (window R)) he

theorem limit_reflection {length sector rows : ℕ → ℕ}
    {D : ∀ n, Q.Equation (Fin (sector n + 1))}
    {c : ∀ n, Fin (sector n + 1) → ℂ}
    (h : ∀ n, PotentialIdentity (length n) (sector n) (rows n) ((D n).eval (c n)) K (μ n))
    (hr : ∀ n, (D n).RealSolution (c n))
    (ha : ∀ n z, AnalyticAt ℂ ((D n).eval (c n)) z)
    (hw : Tendsto (fun n => onSphere (μ n) (h n).1) atTop (𝓝 ν))
    (hk : JointlyMeasurable K)
    (hF : ∀ r : ℕ, ∃ F : ℂ → OnePoint ℂ → Lp ℝ p (window r),
      Represents r K F ∧ Continuous (Function.uncurry F)) :
    ∀ᵐ w ∂volume, limitPotential ν K (conj w) = limitPotential ν K w := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine integral_limit (K:=fun _ => K) (V:=limitPotential ν K) h hr ha hp (fun r => ?_)
  obtain ⟨F,hv,hc⟩ := hF r
  have hu : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  simpa only [add_zero,window] using potential_limit (fun n => (h n).1) hw hu hk hv hc

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.potential_limit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.limit_reflection
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
