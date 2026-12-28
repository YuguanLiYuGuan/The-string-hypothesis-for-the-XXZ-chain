import StringsIX.SelectSimultaneous
import StringsIX.PerResult

/-! The same periodic sine basis has the physical Gibbs estimates,
the real Baxter solutions and all translated potential limits. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open MeasureTheory Twisted
open Step61.Site.Fusion.Spin.MetricForm.Line
open scoped Topology ENNReal Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {α : ℝ}

theorem joint_sine_result (ha : 0 < α) (φ : ℝ) (m : ℕ → ℕ)
    (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
      (μ : ∀ n, Sector n (m n) → Measure Point), Trig.Realization α φ B τ ∧
      SineLines α φ τ q ∧ SineMeasures α φ τ q μ ∧
      (∀ (L : ℕ → ℕ) (_ : ∀ n, 0 < L n) (i : ∀ n, Sector (L n) (m (L n))) (c : ℝ),
        Tendsto (fun n => (m (L n):ℝ)/L n) atTop (𝓝 c) →
        ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
          (ν : Measure (OnePoint ℂ)).real Set.univ = c ∧
          (∃ hm : ∀ n, IsFiniteMeasure (μ (L (σ n)) (i (σ n))),
            Tendsto (fun n => onSphere (μ (L (σ n)) (i (σ n))) (hm n)) atTop (𝓝 ν)) ∧
          LocalLimits (projectedKernel unwind) (fun n => μ (L (σ n)) (i (σ n))) ν ∧
          ∀ v : ℂ, DerivativeLimit (projectedKernel unwind) (differential unwind v) v
            (fun n => μ (L (σ n)) (i (σ n))) ν) ∧
      ∀ (J h β : ℝ), J ≠ 0 →
        (∀ L, 2 ≤ L → ∀ i,
          hamiltonian J h 0 0 (Real.cosh α) φ true L *ᵥ (liftVector (B L i)).ofLp =
            (Trig.physicalEnergy α φ J h B L i : ℂ) • (liftVector (B L i)).ofLp) ∧
      ∀ (M : ℕ) (K : Set ℂ), IsCompact K → K ⊆ Trig.domain α →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Trig.domain α ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ L θ, ‖Trig.pMatrix L (M+1) (anisotropy α) (Twisted.start M α ζ) θ‖ ≤ C) ∧
        ∃ γ : ℝ, Control (Trig.probabilityH α φ J h β B)
          (fun L i ζ => Trig.P α φ L (M+2) (τ L i) (Twisted.start M α ζ) - 1) V γ := by
  obtain ⟨B,τ,q,μ,hB,hq,hμ,hl⟩ := sine_all_limits ha φ m
  exact ⟨B,τ,q,μ,hB,hq,hμ,hl,fun J h β hJ => ⟨Trig.physical_action hB hJ h,
    fun M _ hk hs => Trig.on_compact_for_basis hB hm hint J h β M hk hs⟩⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.joint_sine_result
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
