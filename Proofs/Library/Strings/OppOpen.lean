import StringsIX.OppMean
import StringsIX.OppIXOpenModel

/-! Opposite shifts. The remaining bounds involve no boundary parameters
and no eigenbasis. Only the reverse pass needs the adjoint estimate. -/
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

theorem adjoint_elem (c : Model) (V : c.Basis) (i : c.Site) (X : c.Full) :
    ‖c.element V i (c.sectorPart Xᴴ)‖ = ‖c.element V i (c.sectorPart X)‖ := by
  let v := liftVector (spinBasis V i)
  rw [element_full,element_full]
  change ‖⟪v,Reorder.op Xᴴ v⟫_ℂ‖ = ‖⟪v,Reorder.op X v⟫_ℂ‖
  have e : Reorder.op Xᴴ = ContinuousLinearMap.adjoint (Reorder.op X) := by
    unfold Reorder.op
    rw [← star_eq_conjTranspose,map_star]
    rfl
  rw [e,ContinuousLinearMap.adjoint_inner_right,norm_inner_symm]

theorem tiny.adjoint (h : c.tiny V P X) : c.tiny V P (fun L => (X L)ᴴ) := by
  refine Negligible.of_majorant (q:=fun L i => ‖c.diag m V X L i‖) h ?_
  filter_upwards with L i
  exact (adjoint_elem (c.withLength m L) (V L) i (X L)).le

theorem sublinear.right (A Y : Product.State)
    (hA : sublinear b z Δ (fun L => (A L)ᴴ)) (hY : ∀ L, ‖Y L‖ ≤ B)
    (c : Model)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    c.tiny V (Boundary.thermal b E) (fun L => A L * Y L) := by
  have h : ∀ L, ‖(Y L)ᴴ‖ ≤ B := by
    intro L
    rw [← star_eq_conjTranspose,norm_star]
    exact hY L
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
    ((hA.multiply (X:=fun L => (Y L)ᴴ) h).one c hν hν' ht hz he).adjoint

abbrev auxIndex (c : Model) := DoubleIndex (c.s-1) (c.s-1)
def passDerivative (c : Model) (d : ℂ) (r : Bool) (i j : c.auxIndex) : Product.State :=
  fun L => Opp.error (c.s-1) L (anisotropy c.t) (c.w/2)
    (Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2)) d (Product.order r L) i j

def smallPassDerivative (c : Model) (b z : ℝ) (d : ℂ) :=
  (∀ i j, sublinear b z (Real.cos c.t) (c.passDerivative d false i j)) ∧
  ∀ i j, sublinear b z (Real.cos c.t) (fun L => (c.passDerivative d true i j L)ᴴ)

def primaryPass (c : Model) (r : Bool) (i j : c.auxIndex) : Product.State :=
  fun L => Opp.pair (c.s-1) L (anisotropy c.t) (c.w/2)
    (Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2)) 0 (Product.order r L) i j

def openPart (c : Model) (d : ℂ) (t : c.OpenAux) : Product.State := fun L =>
  Opp.insertion L (Complex.I*c.t) (c.w/2) (Spin.scalar (c.s-1) (Complex.I*c.t) (c.w/2)) d c.openWeight t

theorem openPart_eq (c : Model) (d : ℂ) (t : c.OpenAux) :
    c.openPart d t = fun L =>
      deriv (c.openWeight t) 0 • (c.primaryPass true (Opp.leftI t) (Opp.leftJ t) L *
        c.primaryPass false (Opp.rightI t) (Opp.rightJ t) L) +
      c.openWeight t 0 •
        (c.passDerivative d true (Opp.leftI t) (Opp.leftJ t) L *
          c.primaryPass false (Opp.rightI t) (Opp.rightJ t) L +
         c.primaryPass true (Opp.leftI t) (Opp.leftJ t) L *
          c.passDerivative d false (Opp.rightI t) (Opp.rightJ t) L) := by
  funext L
  simp only [openPart,mul_comm Complex.I,Opp.insertion,Opp.rev,Opp.fwd,
    passDerivative,primaryPass,anisotropy,Product.order,ite_true,Bool.false_eq_true,ite_false]

#print axioms tiny.adjoint
#print axioms sublinear.right
#print axioms openPart_eq
end XXZ.StringsIX.Resonance.Model
end
