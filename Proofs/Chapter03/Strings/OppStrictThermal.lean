import StringsIX.OppStrictSector
import StringsIX.OppIXGeneralSpin

/-! Fixed-particle thermal weights for a prescribed frame. Only the
logarithmic derivative is used, and no continuity of the frame in
the physical angle is needed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1600000
open Gibbs.Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
variable {c : Model} {b z Δ B C : ℝ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob Inversion.Reorder Inversion.Reorder.Fusion Inversion.Reorder.Fusion.Selection
open Spin.MetricForm Spin.MetricForm.Line Model
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
variable {M : ℕ} {phaseBit : Bool} {t x y : ℝ}


variable {a g : ℝ}

def levels (per : Bool) (t a g : ℝ) (V : ∀ L, Frame L (m L))
    (L : ℕ) (i : Sector L (m L)) : ℝ :=
  if per then Twisted.energy t a (liftVector (spinBasis (V L) i))
    else ABA.Energy.meanEnergy t a g (liftVector (spinBasis (V L) i))

omit [∀ L, Nonempty (Sector L (m L))] in
theorem at_fixed (hn : Complex.sinh (Complex.I*t) ≠ 0)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L)) :
    ∀ᶠ L in atTop, ∀ i,
      reduced (Real.cos t) (if periodic then 0 else a) (if periodic then 0 else g)
        (if periodic then a else 0) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (levels periodic t a g V L i:ℂ) • ofLp (liftVector (spinBasis (V L) i)) := by
  cases periodic
  · exact (open_levels hn h).2.1
  exact (periodic_levels hn h).2.1

def law (per : Bool) (t a g : ℝ) (V : ∀ L, Frame L (m L)) (b : ℝ) :=
  Boundary.thermal b (levels per t a g V)

theorem residual_tiny (c : Model) (hn : Complex.sinh (Complex.I*t) ≠ 0)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hu : uniformBulk b z (Real.cos t))
    (ha : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) :
    let v := point (M+1) phaseBit t x y
    let d := strictMean ha x b (Real.cos t) z
    c.tiny V (law periodic t a g V b)
      (fun L => residual periodic (M+1) L t a g v d) := by
  intro v d
  have hv : v.re ≠ 0 := by simp [v,Line.point,anisotropy,hx]
  cases periodic
  · simp only [open_error hn hv]
    exact tiny.total (X:=fun i L => insertion L (anisotropy t) v
      (Spin.scalar (M+1) (anisotropy t) v) d (edgeWeight (Ends.mk t a g) (M+1) v) i)
      fun i => insertion_tiny c hu ha hx hν hν' ht hz (at_fixed hn h) _ i
  simp only [periodic_error]
  refine tiny.total (X:=fun i L => twistW (M+1) a i •
      Opp.error (M+1) L (anisotropy t) v (Spin.scalar (M+1) (anisotropy t) v) d 1 i i) ?_
  intro i
  exact (((strict_small hu ha hx false i i).1).one c hν hν' ht hz (at_fixed hn h)).scale _

#print axioms at_fixed
#print axioms residual_tiny
end XXZ.StringsIX.Resonance.Opp.General
end
