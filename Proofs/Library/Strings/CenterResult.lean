import StringsIX.CenterBoth

/-! Proposition 5.5 with explicit local and remainder estimates.
There are no separate error terms for restrictions, for right-to-left
passes, for replacing finite-volume sums by their means, or for the
motion of the field used to condition on the spin sector. -/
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

def dValue (c : Model) (m : ℕ → ℕ)
    (V : ∀ L, Reorder.Fusion.Selection.Frame L (m L))
    (L : ℕ) (i : Sector L (m L)) :=
  let h := c.withLength m L
  h.element (V L) i (derivM h.M)

def restValue (c : Model) (m : ℕ → ℕ)
    (V : ∀ L, Reorder.Fusion.Selection.Frame L (m L))
    (L : ℕ) (i : Sector L (m L)) :=
  let h := c.withLength m L
  h.element (V L) i h.auxiliaryRest

def cutValue (c : Model) (m : ℕ → ℕ)
    (V : ∀ L, Reorder.Fusion.Selection.Frame L (m L))
    (L : ℕ) (i : Sector L (m L)) :=
  let h := c.withLength m L
  h.element (V L) i (derivM h.cutC)

theorem split_entry (c : Model) (L : ℕ) (i : Sector L (m L)) :
    c.dValue m V L i =
      (c.withLength m L).m * c.fullValue m V false L i + c.fullValue m V true L i +
        c.boundarySlope + c.restValue m V L i - c.cutValue m V L i := by
  dsimp only [dValue,restValue,cutValue,fullValue]
  rw [M_returns,map_sub,map_add,map_add,map_add,map_smul,map_smul,
    exterior_term,(c.withLength m L).element_one (V L) i,smul_eq_mul,smul_eq_mul,mul_one]

theorem derivative_mean {μ₀ μₛ : ℂ}
    (h₀ : c.localMean false b z Δ μ₀) (hₛ : c.localMean true b z Δ μₛ)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i)))
    (hr : Negligible (Boundary.thermal b E) (c.restValue m V))
    (hd : Negligible (Boundary.thermal b E) (c.cutValue m V)) :
    Negligible (Boundary.thermal b E) (fun L i => c.dValue m V L i -
      c.multiplicity*(L:ℂ)*((c.withLength m L).m*μ₀ + μₛ)) := by
  obtain ⟨K,hK⟩ := c.multiplier_bound m
  have ha := (h₀.both hν hν' ht hz he).mul (x:=fun L => (c.withLength m L).m) hK
  have hb := hₛ.both hν hν' ht hz he
  have hc := Negligible.size (Boundary.thermal b E) (x:=fun _ => c.boundarySlope)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine ((((ha.add hb).add hc).add hr).sub hd).congr ?_
  filter_upwards with L i
  rw [split_entry]
  ring

theorem m1_limit {μ₀ μₛ : ℂ}
    (h₀ : c.localMean false b z Δ μ₀) (hₛ : c.localMean true b z Δ μₛ)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i)))
    (hr : Negligible (Boundary.thermal b E) (c.restValue m V))
    (hd : Negligible (Boundary.thermal b E) (c.cutValue m V)) :
    Tendsto (fun L => ∑ i, boltzmann (fun k => -b*E L k) i *
      ‖c.dValue m V L i / (c.multiplicity * (L:ℂ)) -
        ((c.withLength m L).m*μ₀ + μₛ)‖) atTop (𝓝 0) := by
  have h := derivative_mean h₀ hₛ hν hν' ht hz he hr hd
  unfold Negligible at h
  have h' := h.div_const ‖c.multiplicity‖
  rw [zero_div] at h'
  have hm : c.multiplicity ≠ 0 := by unfold multiplicity; split <;> norm_num
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [div_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_sub' (mul_ne_zero hm (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL) : (L:ℂ) ≠ 0)),norm_div,norm_mul,Complex.norm_natCast]
  simp only [Boundary.thermal]
  ring

#print axioms split_entry
#print axioms derivative_mean
#print axioms m1_limit
end XXZ.StringsIX.Resonance.Model
end
