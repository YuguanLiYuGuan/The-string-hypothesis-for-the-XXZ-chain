import StringsIX.OppLength
import StringsIX.OppCentre
import StringsIX.OppIXVarSharp
import StringsIX.OppIXCutTrace
import StringsIX.OppIXConserve

/-! The opposite shifts use the scalar quotient, including the last
node. The centring constant is calculated at the actual real field.
All spectral input is supplied by the strict-strip hypothesis. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 640000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

open Step61.Site.Fusion.Spin.MetricForm.Line
open XXZ.StringsIX.Returns

def centre (hp : Interior M η) (u : ℂ) (b Δ w : ℝ) : ℂ :=
  blockMean (diffF (response hp u)) b w Δ

theorem trace_centre (hu : uniformBulk b z Δ)
    (hc : ∀ᶠ w in 𝓝 z, Caps hp u b w Δ B K δ) (hg : Spin.scalar M η u ≠ 0) :
    ContinuousAt (centre hp u b Δ) z ∧
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ w in 𝓝 z, ∀ n : ℕ, Both (rootAt b w Δ)
      (traceD hp u (centre hp u b Δ w) n) (T * Real.sqrt (n+1)) := by
  have h₀ := hc.self_of_nhds
  have hX := response_diffF_preserves hp u
  have hb := fun k => (h₀.increment hg k).1
  have he : ∀ᶠ w in 𝓝 z, ∀ k, let A := diffF (response hp u) k
      freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤
        incrementCost M B K δ * Real.exp (-δ*k) := by
    filter_upwards [hc] with w hw k
    exact (hw.increment hg k).2
  have hh : ContinuousAt (centre hp u b Δ) z := blockMean_continuous hu hX hb h₀.dg he
  obtain ⟨T,hT,ht⟩ := blockDifference_succ hu hX hb h₀.dg he
  refine ⟨hh,T,hT,?_⟩
  filter_upwards [ht] with w htw n
  rw [centre,traceD_block hp hg]
  exact Both.of_add (htw n false)

private lemma norm_near {f : ℝ → ℂ} (hf : ContinuousAt f z) :
    ∀ᶠ w in 𝓝 z, 1 + ‖f w‖ ≤ 2 + ‖f z‖ := by
  have he : ∀ᶠ w in 𝓝 z, ‖f w‖ < ‖f z‖+1 :=
    hf.norm.eventually (gt_mem_nhds (lt_add_one _))
  exact he.mono fun w hw => by linarith

private theorem centred_bound {T : ℝ} (hT : 0 < T)
    (hc : ∀ᶠ w in 𝓝 z, Caps hp u b w Δ B K δ) (hg : Spin.scalar M η u ≠ 0)
    (f : ℝ → ℂ) (hf : ContinuousAt f z)
    (ht : ∀ᶠ w in 𝓝 z, ∀ n : ℕ, Both (rootAt b w Δ)
      (traceD hp u (f w) n) (T * Real.sqrt (n+1))) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ n : ℕ, 16 ≤ n → ∀ i j,
      Both (rootAt b w Δ) (derivPass M η u (f w) n i j)
        (C * Real.sqrt (n+1)) := by
  refine ⟨twoCost M B K (2 + ‖f z‖) T * (2+δ⁻¹),?_⟩
  filter_upwards [hc,ht,norm_near hf] with w hw htw hd n hn i j
  have h₁ := hw.grow (d:=f w) hg hd hT htw n hn i j
  exact h₁.le (mul_assoc _ _ _).symm.le

theorem uniform_centre (hu : uniformBulk b z Δ)
    (hc : ∀ᶠ w in 𝓝 z, Caps hp u b w Δ B K δ) (hg : Spin.scalar M η u ≠ 0) :
    ContinuousAt (centre hp u b Δ) z ∧
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ n : ℕ, 16 ≤ n → ∀ i j,
      Both (rootAt b w Δ) (derivPass M η u (centre hp u b Δ w) n i j)
        (C * Real.sqrt (n+1)) := by
  obtain ⟨hh,T,hT,ht⟩ := trace_centre hu hc hg
  exact ⟨hh,centred_bound hT hc hg _ hh ht⟩

#print axioms trace_centre
#print axioms uniform_centre
end XXZ.StringsIX.Resonance.Opp
end
