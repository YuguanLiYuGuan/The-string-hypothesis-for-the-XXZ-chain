import StringsIX.SelectNorm
import StringsIX.SelectPaths

/-! Simultaneous application on actual prescribed bases with arbitrary
length, sector and target boundary paths. One weakly convergent
subsequence suffices for all observing radii and translations. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory
open scoped ENNReal

def LocalLimits (K : ℂ → Point → ℝ) (μ : ℕ → Measure Point)
    (ν : FiniteMeasure (OnePoint ℂ)) : Prop :=
  (∀ᵐ w ∂volume, limitPotential ν K (conj w) = limitPotential ν K w) ∧
  ∀ p : ℝ≥0∞, 1 ≤ p → p < 2 → ∀ R : ℝ, ∀ u : ℕ → ℂ, ∀ a : ℂ,
    Tendsto u atTop (𝓝 a) →
      Tendsto (fun n => eLpNorm
        ((fun w => ∫ x, K (w+u n) x ∂μ n) -
         (fun w => limitPotential ν K (w+a))) p (window R)) atTop (𝓝 0)

theorem limits_of_identity {L M d : ℕ → ℕ} {K : ℂ → Point → ℝ}
    {μ : ℕ → Measure Point} {ν : FiniteMeasure (OnePoint ℂ)}
    {D : ∀ n, Q.Equation (Fin (M n + 1))} {q : ∀ n, Fin (M n + 1) → ℂ}
    (h : ∀ n, PotentialIdentity (L n) (M n) (d n) ((D n).eval (q n)) K (μ n))
    (hr : ∀ n, (D n).RealSolution (q n))
    (ha : ∀ n z, AnalyticAt ℂ ((D n).eval (q n)) z)
    (hw : Tendsto (fun n => onSphere (μ n) (h n).1) atTop (𝓝 ν))
    (hk : JointlyMeasurable K)
    (hc : ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p < 2 → ContinuousKernel p K) :
    LocalLimits K μ ν := by
  constructor
  · exact limit_reflection h hr ha hw hk (p:=1) (fun r => hc 1 (by norm_num) r)
  intro p hp hq R u a hu
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact (hc p hq).limit hk (fun n => (h n).1) hw hu R

variable {L M : ℕ → ℕ} {k s : ℕ} {t : ℝ} {b d : ℕ → ℝ} {per : Bool} {c : ℝ}

def Selected.Limits (S : ∀ n, Selected per (L n) (M n) k s t (b n) (d n)) (c : ℝ) : Prop :=
  ∀ i : ∀ n, Sector (L n) (M n),
    ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => onSphere ((S (σ n)).μ (i (σ n)))
        ((S (σ n)).potential (i (σ n))).1) atTop (𝓝 ν) ∧
      (ν : Measure (OnePoint ℂ)).real Set.univ = c ∧
      LocalLimits (projectedKernel id) (fun n => (S (σ n)).μ (i (σ n))) ν

theorem Selected.limits (S : ∀ n, Selected per (L n) (M n) k s t (b n) (d n))
    (hc : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 c)) : Selected.Limits S c := by
  intro i
  obtain ⟨ν,σ,hσ,hw,hm⟩ := Selected.subsequence S i hc
  refine ⟨ν,σ,hσ,hw,hm,?_⟩
  apply limits_of_identity (L:=L ∘ σ) (M:=M ∘ σ) (d:=fun _ => passes per)
    (D:=fun n => equation per (L (σ n)) (M (σ n)) t (b (σ n)) (d (σ n))
      ((S (σ n)).τ (i (σ n)))) (q:=fun n => (S (σ n)).q (i (σ n)))
    (fun n => (S (σ n)).potential (i (σ n))) (fun n => ((S (σ n)).joint (i (σ n))).2)
    _ hw hyperbolic_measurable (fun _ _ hq => hyperbolic_lp hq)
  exact fun n => polynomial_entire per t (b (σ n)) (d (σ n))
    (S (σ n)).τ (S (σ n)).q (i (σ n))

theorem prescribed_limits (hr : ∀ n, Rellich (Sector (L n) (M n))) (hn : sinh (I*t) ≠ 0)
    (hL : ∀ n, 0 < L n) (hs : 0 < s) (per : Bool) (k : ℕ) (b d : ℕ → ℝ)
    (hc : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 c)) :
    ∃ S : ∀ n, Selected per (L n) (M n) k s t (b n) (d n), Selected.Limits S c := by
  obtain ⟨S⟩ := select_paths hr hn hL hs per k b d
  exact ⟨S,Selected.limits S hc⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.limits_of_identity
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Selected.limits
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.prescribed_limits
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
