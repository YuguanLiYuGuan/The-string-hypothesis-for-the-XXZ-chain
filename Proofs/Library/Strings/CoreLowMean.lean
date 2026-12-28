import StringsIX.CoreTiny
import StringsIX.CoreLowBlock
import StringsIX.LowerIXDerivative

/-! The whole derivative of the shorter fused trace is negligible.
Only bounded thermal norms after the cut are needed. -/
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


theorem strip.lo_products (h : c.strip) (j k : c.Core)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :

    let J := fun X Y : Product.State =>
      c.tiny V (Boundary.thermal b E) (fun L => X L * Y L)
    J (c.lo₀ true j k) (c.lo₀ false k j) ∧
    J (c.lo₁ true j k) (c.lo₀ false k j) ∧
    J (c.lo₀ true j k) (c.lo₁ false k j) := by
  obtain ⟨ha,hb⟩ := lo_tests h b z Δ true j k
  obtain ⟨hc,hd⟩ := lo_tests h b z Δ false k j
  simp only [testPass,ite_true,Bool.false_eq_true,ite_false] at ha hb hc hd
  exact ⟨short.two (A:=c.lo₀ true j k) ha hc c hν hν' ht hz he,
    short.two (A:=c.lo₁ true j k) hb hc c hν hν' ht hz he,
    short.two (A:=c.lo₀ true j k) ha hd c hν hν' ht hz he⟩

theorem strip.lower_mean (h : c.strip)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :

    c.tiny V (Boundary.thermal b E) (fun n => derivM (c.lowerTrace n)) := by
  cases hp : c.per
  · simp only [c.lowerTrace_deriv_open hp]
    refine tiny.total fun j => tiny.total fun k => ?_
    obtain ⟨hu,hv,hw⟩ := h.lo_products j k hν hν' ht hz he
    exact (hu.scale (deriv (c.lowerMobile j k) 0)).plus
      ((hv.plus hw).scale (c.lowerMobile j k 0))
  simp only [c.lowerTrace_deriv_periodic hp]
  refine tiny.total fun i => ?_
  have hi := (lo_tests h b z Δ false i i).2
  simp only [testPass,Bool.false_eq_true,ite_false] at hi
  have h' : c.tiny V (Boundary.thermal b E) (c.lo₁ false i i) :=
    short.one hi c hν hν' ht hz he
  exact h'.scale (c.lowerTwist i)

#print axioms strip.lo_products
#print axioms strip.lower_mean
end XXZ.StringsIX.Resonance.Model
end
