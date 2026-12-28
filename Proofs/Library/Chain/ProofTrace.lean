import ProofTraceBound
import Bridge.AxisSplitLimit
import StringsIX.OppStrip

/-! Thermal/05_column.tex:71–74 in all three cases of the XXZ chain. -/
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits)
open StringsIX.Resonance.Opp (Both transport)
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ}
  {e f : ι → ℂ} {b z Δ B K δ : ℝ}

open Step61.Site.Fusion.Spin.MetricForm (Line.anisotropy Line.point)

def Estimate (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) (z Δ : ℝ) : Prop :=
  ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ l n : ℕ,
    Both (rootAt 0 z Δ) (term H l n - retained H e f l n)
      (C * (Real.exp (-γ*n) + Real.exp (-γ*l)))

theorem estimate [Nonempty ι] (hl : Laws H e f) (h : CapsR H e f 0 z Δ B K δ) :
    Estimate H e f z Δ := by
  have hB := h.pos
  have hK := h.kg
  have hp := card_pos (ι := ι)
  have hc : 0 < coeffLong ι B K := by unfold coeffLong; positivity
  exact ⟨_,δ,hc.trans_le (le_max_left _ _),h.dg,bound hl h⟩

theorem isotropic (M : ℕ) {x y : ℝ} (hx : x ≠ 0) (hy : |y| < 1) (z : ℝ) :
    Estimate (localF id (M+1) Complex.I (Product.Rational.pt (M+1) x y))
      (lineF id (M+1) Complex.I) (dualF id (M+1) Complex.I) z 1 := by
  obtain ⟨_,_,_,h⟩ := rat_bulk M hx hy 0 z 1
  exact estimate h.laws h.caps.self_of_nhds

theorem easyAxis (M : ℕ) {t x y : ℝ} (hx : Real.sin (x/2) ≠ 0) (hy : |y| < t) (z : ℝ) :
    Estimate (localF Complex.sinh (M+1) (t:ℂ) (Product.Sine.pt (M+1) t x y))
      (lineF Complex.sinh (M+1) (t:ℂ)) (dualF Complex.sinh (M+1) (t:ℂ)) z (Real.cosh t) := by
  obtain ⟨_,_,_,h⟩ := sine_bulk M hy hx 0 z (Real.cosh t)
  exact estimate h.laws h.caps.self_of_nhds

theorem easyPlane {M : ℕ} {ph : Bool} {t x y : ℝ}
    (ha : PassNorm.Admissible (M+1) ph t y) (hx : x ≠ 0) (z : ℝ) :
    Estimate (localF Complex.sinh (M+1) (Line.anisotropy t) (Line.point (M+1) ph t x y))
      (lineF Complex.sinh (M+1) (Line.anisotropy t))
      (dualF Complex.sinh (M+1) (Line.anisotropy t)) z (Real.cos t) := by
  have hp : ScalarQuotient.Interior (M+1) (Line.anisotropy t) :=
    Product.Recovery.interior_nonzero ha.positive
  have hl := laws_sinh hp (ScalarQuotient.scalar_ne_point (M+1) ph t y hx)
  obtain ⟨_,_,_,h⟩ := Opp.strict_caps 0 z (Real.cos t) ha hx hp
  have h0 := h.self_of_nhds
  obtain ⟨_,_,_,hc⟩ := capsR_of_decay (z:=z) hl h0.pos
    (fun n i j => by rw [PairAxis.passR_sinh,← Opp.normal_P]; exact h0.norm n i j)
    h0.pos h0.dg
    (h.mono fun w hw n i j => by rw [PairAxis.resR_sinh hp]; exact hw.res n i j)
  exact estimate hl hc.self_of_nhds

#print axioms estimate
#print axioms isotropic
#print axioms easyAxis
#print axioms easyPlane
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
end
