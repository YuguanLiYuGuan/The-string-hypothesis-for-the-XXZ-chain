import StringsIX.SelectDerivativeLimit

/-! Choose the complete finite bases first. For any subsequent choice of
lines, a single subsequence gives both scalar and directional limits. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open MeasureTheory Twisted
open scoped Topology ENNReal
set_option maxHeartbeats 1700000

theorem prescribed_all_limits {L M : ℕ → ℕ} (k : ℕ) {s : ℕ} {t c : ℝ} (hr : ∀ n, Rellich (Sector (L n) (M n))) (hn : sinh (I*t) ≠ 0)
    (hL : ∀ n, 0 < L n) (hs : 0 < s) (per : Bool) (b d : ℕ → ℝ)
    (hc : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 c))
    : ∃ S : ∀ n, Selected per (L n) (M n) k s t (b n) (d n),
      ∀ i : ∀ n, Sector (L n) (M n),
    ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => onSphere ((S (σ n)).μ (i (σ n)))
        ((S (σ n)).potential (i (σ n))).1) atTop (𝓝 ν) ∧
      (ν : Measure (OnePoint ℂ)).real Set.univ = c ∧
      LocalLimits (projectedKernel id) (fun n => (S (σ n)).μ (i (σ n))) ν ∧
      ∀ v : ℂ, DerivativeLimit (projectedKernel id) (differential id v) v
        (fun n => (S (σ n)).μ (i (σ n))) ν := by
  obtain ⟨S⟩ := select_paths hr hn hL hs per k b d
  exact ⟨S,Selected.all_limits S hc⟩

variable {α : ℝ}

theorem sine_all_limits (ha : 0 < α) (φ : ℝ) (m : ℕ → ℕ) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
      (μ : ∀ n, Sector n (m n) → Measure Point), Trig.Realization α φ B τ ∧
      SineLines α φ τ q ∧ SineMeasures α φ τ q μ ∧
      ∀ (L : ℕ → ℕ) (_ : ∀ n, 0 < L n) (i : ∀ n, Sector (L n) (m (L n))) (c : ℝ),
        Tendsto (fun n => (m (L n):ℝ)/L n) atTop (𝓝 c) →
        ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
          (ν : Measure (OnePoint ℂ)).real Set.univ = c ∧
          (∃ hm : ∀ n, IsFiniteMeasure (μ (L (σ n)) (i (σ n))),
            Tendsto (fun n => onSphere (μ (L (σ n)) (i (σ n))) (hm n)) atTop (𝓝 ν)) ∧
          LocalLimits (projectedKernel unwind) (fun n => μ (L (σ n)) (i (σ n))) ν ∧
          ∀ v : ℂ, DerivativeLimit (projectedKernel unwind) (differential unwind v) v
            (fun n => μ (L (σ n)) (i (σ n))) ν := by
  obtain ⟨B,τ,q,μ,hB,hq,hμ,hl⟩ := sine_limits ha φ m
  refine ⟨B,τ,q,μ,hB,hq,hμ,?_⟩
  intro L hL i c hc
  obtain ⟨ν,σ,hσ,hm,⟨hf,hw⟩,hv⟩ := hl L hL i c hc
  exact ⟨ν,σ,hσ,hm,⟨hf,hw⟩,hv,hμ.derivatives (L:=L ∘ σ)
    (fun n => hL (σ n)) (fun n => i (σ n)) hw⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.prescribed_all_limits
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sine_all_limits
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
