import StringsIX.OppTiny
import StringsIX.OppOpen
import StringsIX.OppIXBase
import StringsIX.NodeAll

/-! The same two local estimates serve for all boundary fields and
twists, including the auxiliary values in the interpolation. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1800000


open Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
variable {c : Model} {b z Δ B C γ δ : ℝ} {r a : Bool}
  {Z : ℝ → ℕ → ℂ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob Inversion.Reorder

variable {X Y : Product.State}
  {P : Weights (fun L => Sector L (m L))}


open Inversion.Reorder.Fusion Inversion.Reorder.Fusion.Selection
open Spin.MetricForm Spin.MetricForm.Line
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)} {d : ℂ}

theorem smallPassDerivative.part (h : c.smallPassDerivative b z d) (hs : c.strip)
    (t : c.OpenAux)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    c.tiny V (c.sectorLaw m V b) (c.openPart d t) := by
  let A := c.primaryPass true (Opp.leftI t) (Opp.leftJ t)
  let Y := c.primaryPass false (Opp.rightI t) (Opp.rightJ t)
  have he := at_angle hf
  have hA : short b z (Real.cos c.t) (fun L => (A L)ᴴ) :=
    (hs.pair_short b z (Real.cos c.t) (Product.order true) (Opp.leftI t) (Opp.leftJ t)).2
  have hY : short b z (Real.cos c.t) Y :=
    (hs.pair_short b z (Real.cos c.t) (Product.order false) (Opp.rightI t) (Opp.rightJ t)).1
  obtain ⟨K,hK,hb⟩ := hs.pair_bound
  have hX : ∀ L, ‖A L‖ ≤ K := fun L => hb L _ _ _
  have hZ : ∀ L, ‖Y L‖ ≤ K := fun L => hb L _ _ _
  have h₀ : c.tiny V (c.sectorLaw m V b) (fun L => A L * Y L) :=
    short.two (A:=A) (Y:=Y) hA hY c hν hν' ht hz he
  have h₁ := sublinear.right (c.passDerivative d true (Opp.leftI t) (Opp.leftJ t)) Y
    (h.2 _ _) hZ c hν hν' ht hz he
  have h₂ := ((h.1 (Opp.rightI t) (Opp.rightJ t)).multiply
    (X:=A) hX).one c hν hν' ht hz he
  rw [openPart_eq]
  exact (h₀.scale (deriv (c.openWeight t) 0)).plus ((h₁.plus h₂).scale (c.openWeight t 0))

theorem smallPassDerivative.fixed (h : c.smallPassDerivative b z d) (hs : c.strip)
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    c.oppositeMean m b d := by
  intro W g a hf
  have hp := hs.small_product hf (hs.small_C hf hν hν' ht hz).hc
  have hi : ν < 1 := hν'.trans_lt (by norm_num)
  refine c.mean_of_error hf ?_ ?_ hp
  · intro L x y
    cases e : c.per
    · exact (c.withLength m L).oppositeSpin_open_diff e x y
    · exact (c.withLength m L).opposite_periodic_diff e x y
  cases e : c.per
  · have hh : (fun L => (c.withLength m L).opposite_error d) =
        fun L => ∑ i, c.openPart d i L :=
      funext fun L => (c.withLength m L).oppositeSpin_open_error e d
    rw [hh]
    exact tiny.total (X:=c.openPart d) (fun i => h.part hs i hf hν hi ht hz)
  · exact c.periodic_tiny e fun i => (h.1 i i).one c hν hi ht hz (at_angle hf)

theorem smallPassDerivative.common (h : c.smallPassDerivative b z d) (hs : c.strip)
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    c.commonOpposite m b d := by
  refine ⟨smallPassDerivative.fixed (c:=c.plain) h hs hν hν' ht hz,
    h.fixed hs hν hν' ht hz,?_⟩
  exact (Eventually.of_forall fun x =>
    smallPassDerivative.fixed (c:=c.setB x) h hs hν hν' ht hz).frequently

#print axioms smallPassDerivative.part
#print axioms smallPassDerivative.fixed
#print axioms smallPassDerivative.common
end XXZ.StringsIX.Resonance.Model
end
