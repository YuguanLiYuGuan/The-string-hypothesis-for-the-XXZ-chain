import StringsIX.CenterParts
import StringsIX.CenterResult

/-! Summing the residual entries of the actual auxiliary matrices. -/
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


variable {j k : c.Height}

theorem expand_open (c : Model) (W : c.Basis) (i : c.Site) (j k : c.Height) :
    let R := fun (A B : c.Full) => c.element W i (c.sectorPart (A*B))
    c.element W i (c.sectorPart (derivM (c.opTerm (j,k)))) =
      deriv (c.mobile j k) 0 * R (c.backward j k 0) (c.forward k j 0) +
      c.mobile j k 0 * (R (derivM (c.backward j k)) (c.forward k j 0) +
        R (c.backward j k 0) (derivM (c.forward k j))) := by
  simp only [opTerm_deriv,sectorPart_add,sectorPart_smul,map_add,map_smul,smul_eq_mul]

theorem PassBounds.opened (h : c.PassBounds b z Δ) (hp : c.per = false)
    (e : (j,k) ∈ exceptTwo (c.sameEnd false) (c.sameEnd true))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    Negligible (Boundary.thermal b E) (fun L i =>
      let u := c.withLength m L
      u.element (V L) i (u.sectorPart (derivM (u.opTerm (j,k))))) := by
  obtain ⟨h₀,h₁,h₂⟩ := h.products hp e hν hν' ht hz he
  have e₀ := h₀.mul (x:=fun _ => deriv (c.mobile j k) 0)
    (Eventually.of_forall fun _ => le_refl _)
  have e₁ := (h₁.add h₂).mul (x:=fun _ => c.mobile j k 0)
    (Eventually.of_forall fun _ => le_refl _)
  refine (e₀.add e₁).congr ?_
  filter_upwards with L i
  exact ((c.withLength m L).expand_open (V L) i j k).symm

theorem PassBounds.neglect (h : c.PassBounds b z Δ)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    Negligible (Boundary.thermal b E) (c.restValue m V) := by
  cases hp : c.per
  · let Ŵ := fun (ij : c.Height × c.Height) (L : ℕ) (i : Sector L (m L)) =>
      let u := c.withLength m L
      u.element (V L) i (u.sectorPart (derivM (u.opTerm ij)))
    refine (negligible_finset (A:=Ŵ) (exceptTwo (c.sameEnd false) (c.sameEnd true))
      (w:=Boundary.thermal b E) (fun ⟨j,k⟩ e => h.opened hp e hν hν' ht hz he)).congr ?_
    filter_upwards with L i
    have ha : (c.withLength m L).per = false := hp
    dsimp only [restValue]
    simp only [auxiliaryRest,ha,Bool.false_eq_true,ite_false,openRest,map_sum]
    rfl
  · let Ŵ := fun (j : c.Height) (L : ℕ) (i : Sector L (m L)) =>
      let u := c.withLength m L
      u.element (V L) i (u.sectorPart (derivM (u.perTerm j)))
    refine (negligible_finset (A:=Ŵ) (exceptTwo (c.terminal false) (c.terminal true))
      (w:=Boundary.thermal b E) (fun j e => h.one_pass e hν hν' ht hz he)).congr ?_
    filter_upwards with L i
    have ha : (c.withLength m L).per = true := hp
    dsimp only [restValue]
    simp only [auxiliaryRest,ha,ite_true,perRest,map_sum]
    rfl

#print axioms PassBounds.opened
#print axioms PassBounds.neglect
end XXZ.StringsIX.Resonance.Model
end
