import StringsIX.CoreLimit
import StringsIX.SelectResonance

/-! Select the same joint basis for the whole strip before testing
the expectation. No field or spectral-parameter choice enters its selection. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1800000


open Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator
variable {c : Model} {b z Δ B C γ δ : ℝ} {r a : Bool}
  {Z : ℝ → ℕ → ℂ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob

open Reorder.Fusion Selection

def onStrip (c : Model) (w : ℂ) (hw : w.re ≠ 0) := {c with w := w, hw := hw}

theorem return_limit (hr : ∀ L, Rellich (Sector L (m L)))
    (hc : c.p.Coprime c.s) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) :
    ∃ (V : ∀ L, Frame L (m L)) (f : Ends.Values m) (q : ∀ L, Coeff L (m L)),
      (∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L)) ∧
      ∀ b : ℝ, ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
        ((b = 0 ∨ uniformBulk b z (Real.cos c.t)) →
          ∀ (w : ℂ) (hw : w.re ≠ 0), |w.im-Real.pi| < Real.pi / (c.s:ℝ) →
            let u := c.onStrip w hw
            u.M1 m V b (u.mu false b z (Real.cos c.t)) (u.mu true b z (Real.cos c.t))) := by
  choose V f q h using fun L => prescribe (hr L) c.hn c.hs c.per c.p c.b c.d
  refine ⟨V,f,q,h,fun b => ?_⟩
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := field_unique b (Real.cos c.t) hν hν'
  refine ⟨z,hz,hz',fun hu w hw he => ?_⟩
  have hU : uniformBulk b z (Real.cos c.t) := by
    rcases hu with rfl|hU
    · exact bulk_zero _ _
    exact hU
  have hs : (c.onStrip w hw).strip := ⟨hc,he⟩
  exact hs.prescribed hU h hν hν' ht hz'

#print axioms return_limit
end XXZ.StringsIX.Resonance.Model
end
