import StringsIX.CenterLimit
import StringsIX.CenterScale
import StringsIX.CenterDiagonal
/-! The leading term in (m1limit) at prescribed particle number.
No assumption on convergence of the centering or the conditioned mean. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 760000


open Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator
variable {c : Model} {b z Δ B C γ δ : ℝ} {r a : Bool}
  {Z : ℝ → ℕ → ℂ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

def withLength (c : Model) (m : ℕ → ℕ) (L : ℕ) : Model :=
  { c with L := L, N := m L }

def passValue (c : Model) (r a : Bool) (m : ℕ → ℕ)
    (V : ∀ L, Reorder.Fusion.Selection.Frame L (m L))
    (L : ℕ) (i : Sector L (m L)) : ℂ :=
  let h := c.withLength m L
  h.element (V L) i (h.sectorPart (c.returnOp a (order r L)))

theorem pass_centered (u : Model) (W : u.Basis) (j : u.Site) (T : u.Full) (x : ℂ) :
    ‖u.element W j (u.sectorPart T) - x‖ ≤
      ‖Reorder.op (T-x • 1) (liftVector (spinBasis W j))‖ := by
  have h := u.estimate_full W j (T-x • 1)
  simp only [u.sectorPart_sub,u.sectorPart_smul,u.sectorPart_one,map_sub,map_smul,
    element_one,smul_eq_mul,mul_one] at h
  exact h

theorem Estimates.go (h : c.Estimates r a b z Δ B C γ δ Z)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    Prob.Negligible (Boundary.thermal b E) (fun L i =>
      c.passValue r a m V L i - (L:ℂ) * ∑' k, Z z k) := by
  refine moving_return (eigen:=fun L => spinBasis (V L)) (m:=m) (φ:=φ) hν hν' ht hz he
    (c.passValue r a m V) 4 (∑' k, Z z k) ?_
  intro s hs
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  refine ⟨fun n => c.centered r a n (Z (s n)),fun n => ∑' k, Z (s n) k,
    passCost B C γ δ J,h.continuous.tendsto.comp hs,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1,hs.eventually hJ,hs.eventually h.localBounds,
      hs.eventually h.bulk,hs.eventually h.covariance] with L hL hj hr ho hc
    have hy := xxz_at_length hL h.hb h.hd h.hc h.hg hj hr (c.array_inserted r a) ho
      (hc L) (R:=L) (Or.inr rfl)
    dsimp only at hy
    rw [main_returns] at hy
    rw [←mul_assoc]
    exact hy.1
  · filter_upwards with L i
    exact pass_centered (c.withLength m L) (V L) i
      (c.returnOp a (order r L)) ((L:ℂ) * ∑' k, Z (s L) k)

#print axioms pass_centered
#print axioms Estimates.go
end XXZ.StringsIX.Resonance.Model
end
