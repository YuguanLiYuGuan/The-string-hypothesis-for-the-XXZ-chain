import StringsIX.CenterPiece

/-! A derivative ending at an auxiliary endpoint is multiplied by a
zero block unless the entire term was already extracted as a return. -/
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

theorem short_drop (c : Model) (A Y : Product.State)
    (h : ∀ L, A L * Y L = 0)
    (m : ℕ → ℕ) [∀ L, Nonempty (Sector L (m L))]
    (V : ∀ L, Reorder.Fusion.Selection.Frame L (m L))
    (p : Weights (fun L => Sector L (m L))) :
    Negligible p (c.diag m V (fun L => A L * Y L)) := by
  have e (L : ℕ) (i : Sector L (m L)) :
      c.diag m V (fun L => A L * Y L) L i = 0 := by
    dsimp only [diag]
    rw [h]
    exact map_zero ((c.withLength m L).element (V L) i)
  unfold Negligible
  simp only [e,norm_zero,mul_zero,Finset.sum_const_zero,zero_div]
  exact tendsto_const_nhds

theorem PassBounds.products (h : c.PassBounds b z Δ) (hp : c.per = false)
    (e : (j,k) ∈ exceptTwo (c.sameEnd false) (c.sameEnd true))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    let J := fun X Y : Product.State =>
      Negligible (Boundary.thermal b E) (c.diag m V (fun L => X L * Y L))
    J (c.run₀ true j k) (c.run₀ false k j) ∧
    J (c.run₁ true j k) (c.run₀ false k j) ∧
    J (c.run₀ true j k) (c.run₁ false k j) := by
  have ha := run₀_test h hp true e
  have hb := run₀_test h hp false (swap_except e)
  simp only [testPass,ite_true,Bool.false_eq_true,ite_false] at ha hb
  refine ⟨short.two (A:=c.run₀ true j k) ha hb c hν hν' ht hz he,?_,?_⟩
  · by_cases hk : c.innerHeight k
    · have hc := h.first true j k (.inl hp) hk
      simp only [testPass,ite_true] at hc
      exact short.two (A:=c.run₁ true j k) hc hb c hν hν' ht hz he
    exact c.short_drop (c.run₁ true j k) (c.run₀ false k j) (fun L => by rw [run_vanish false (swap_except e) hk,mul_zero]) _ _ _
  · by_cases hj : c.innerHeight j
    · have hc := h.first false k j (.inl hp) hj
      simp only [testPass,Bool.false_eq_true,ite_false] at hc
      exact short.two (A:=c.run₀ true j k) ha hc c hν hν' ht hz he
    exact c.short_drop (c.run₀ true j k) (c.run₁ false k j) (fun L => by rw [run_vanish true e hj,zero_mul]) _ _ _

theorem PassBounds.one_pass (h : c.PassBounds b z Δ)
    (e : j ∈ exceptTwo (c.terminal false) (c.terminal true))
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    Negligible (Boundary.thermal b E) (fun L i =>
      let u := c.withLength m L
      u.element (V L) i (u.sectorPart (derivM (u.perTerm j)))) := by
  have hj : c.innerHeight j := by
    simp [exceptTwo] at e
    intro a
    cases a <;> tauto
  have hc := h.first false j j (.inr ⟨rfl,rfl⟩) hj
  simp only [testPass,Bool.false_eq_true,ite_false] at hc
  refine ((short.one hc c hν hν' ht hz he).mul (c.twist_bound j m)).congr ?_
  filter_upwards with L i
  suffices ∀ (u : Model) (i : u.Site) (j : u.Height) (W : u.Basis),
      u.twistCoeff j * u.element W i (u.sectorPart (derivM (u.forward j j))) =
        u.element W i (u.sectorPart (derivM (u.perTerm j))) from
    this (c.withLength m L) i j (V L)
  intro u i j W
  rw [perTerm_deriv,sectorPart_smul,map_smul,smul_eq_mul]

#print axioms PassBounds.products
#print axioms PassBounds.one_pass
end XXZ.StringsIX.Resonance.Model
end
