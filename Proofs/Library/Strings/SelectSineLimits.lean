import StringsIX.SelectApplied
import StringsIX.SelectCylinder

/-! The periodic chain with sine weights needs no perturbation
hypothesis for the simultaneous choice or the potential limits. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory Twisted
open scoped ENNReal
variable {m : ℕ → ℕ} {α φ : ℝ} {τ : Ends.Values m} {q : ∀ n, Coeff n (m n)}

def SineMeasures (α φ : ℝ) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (μ : ∀ n, Sector n (m n) → Measure Point) : Prop :=
  ∀ n, 0 < n → ∀ i, (∃ r j k : ℕ, ∃ u : Fin r → ℂ, j+r+k = m n ∧
    μ n i = rootMeasure 1 n (positions u (project unwind) origin infinity j k)) ∧
    PotentialIdentity n (m n) 1 ((sine α φ τ n i).eval (q n i)) (projectedKernel unwind) (μ n i)

theorem SineLines.measures (h : SineLines α φ τ q) : ∃ μ, SineMeasures α φ τ q μ := by
  have ht (n : ℕ) (i : Sector n (m n)) : ∃ ρ : Measure Point, 0 < n →
      (∃ r j k : ℕ, ∃ u : Fin r → ℂ, j+r+k = m n ∧
      ρ = rootMeasure 1 n (positions u (project unwind) origin infinity j k)) ∧
      PotentialIdentity n (m n) 1 ((sine α φ τ n i).eval (q n i)) (projectedKernel unwind) ρ := by
    by_cases hn : 0 < n
    · obtain ⟨_,_,r,u,_,_,_,he,_,_,_,hμ⟩ := h.periodic_measure hn i
      exact ⟨_,fun _ => ⟨⟨r,_,_,u,he,rfl⟩,hμ⟩⟩
    exact ⟨0,fun h' => (hn h').elim⟩
  choose μ hh using ht
  exact ⟨μ,fun n hn i => hh n i hn⟩

theorem sine_limits (ha : 0 < α) (φ : ℝ) (m : ℕ → ℕ) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
      (μ : ∀ n, Sector n (m n) → Measure Point), Trig.Realization α φ B τ ∧
      SineLines α φ τ q ∧ SineMeasures α φ τ q μ ∧
      ∀ (L : ℕ → ℕ) (_ : ∀ n, 0 < L n) (i : ∀ n, Sector (L n) (m (L n))) (c : ℝ),
        Tendsto (fun n => (m (L n):ℝ)/L n) atTop (𝓝 c) →
        ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
          (ν : Measure (OnePoint ℂ)).real Set.univ = c ∧
          (∃ hm : ∀ n, IsFiniteMeasure (μ (L (σ n)) (i (σ n))),
            Tendsto (fun n => onSphere (μ (L (σ n)) (i (σ n))) (hm n)) atTop (𝓝 ν)) ∧
          LocalLimits (projectedKernel unwind) (fun n => μ (L (σ n)) (i (σ n))) ν := by
  obtain ⟨B,τ,hB⟩ := Trig.realization ha φ m
  obtain ⟨q,hq⟩ := select_sine hB
  obtain ⟨μ,hμ⟩ := hq.measures
  refine ⟨B,τ,q,μ,hB,hq,hμ,?_⟩
  intro L hL i c hc
  have h n := (hμ (L n) (hL n) (i n)).2
  obtain ⟨ν,σ,hσ,hw,hm⟩ := potential_subsequence h hc
  refine ⟨ν,σ,hσ,hm,⟨fun n => (h (σ n)).1,hw⟩,?_⟩
  exact limits_of_identity (L:=L ∘ σ) (M:=fun n => m (L (σ n))) (d:=fun _ => 1)
    (D:=fun n => sine α φ τ (L (σ n)) (i (σ n))) (q:=fun n => q (L (σ n)) (i (σ n)))
    (fun n => h (σ n)) (fun n => (hq _ _).2.2) (fun n => sine_entire _ _ _ _ _ _) hw
    sine_measurable (fun _ _ hz => sine_lp hz)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SineLines.measures
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sine_limits
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
