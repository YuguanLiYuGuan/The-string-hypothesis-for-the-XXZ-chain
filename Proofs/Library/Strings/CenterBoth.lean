import StringsIX.CenterMain
/-! A return in each pass is centered at the same local expectation.
For a periodic chain only the direct pass is used. -/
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

def multiplicity (c : Model) : ℂ := if c.per then 1 else 2

def localMean (c : Model) (a : Bool) (b z Δ : ℝ) (μ : ℂ) : Prop :=
  ∀ r : Bool, (r = false ∨ c.per = false) →
    ∃ B C γ δ Z, c.Estimates r a b z Δ B C γ δ Z ∧ ∑' k, Z z k = μ

def fullValue (c : Model) (m : ℕ → ℕ)
    (V : ∀ L, Reorder.Fusion.Selection.Frame L (m L))
    (a : Bool) (L : ℕ) (i : Sector L (m L)) :=
  let h := c.withLength m L
  h.element (V L) i (h.allReturns a)

theorem localMean.both {μ : ℂ} (h : c.localMean a b z Δ μ)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    Prob.Negligible (Boundary.thermal b E) (fun L i =>
      c.fullValue m V a L i - c.multiplicity*(L:ℂ)*μ) := by
  obtain ⟨_,_,_,_,Z₀,h₀,e₀⟩ := h false (.inl rfl)
  have hD := h₀.go hν hν' ht hz he
  rw [e₀] at hD
  cases hp : c.per
  · obtain ⟨_,_,_,_,Z₁,h₁,e₁⟩ := h true (.inr hp)
    have hR := h₁.go hν hν' ht hz he
    rw [e₁] at hR
    refine (hR.add hD).congr ?_
    filter_upwards with L i
    have e : (c.withLength m L).per = false := hp
    dsimp only [fullValue]
    simp only [allReturns,e, Bool.false_eq_true,ite_false,map_add,multiplicity,hp]
    change _ = c.passValue true a m V L i + c.passValue false a m V L i - 2*(L:ℂ)*μ
    ring
  · refine hD.congr ?_
    filter_upwards with L i
    have e : (c.withLength m L).per = true := hp
    dsimp only [fullValue]
    simp only [allReturns,e,ite_true,multiplicity,hp,one_mul]
    rfl

theorem multiplier_bound (c : Model) (m : ℕ → ℕ) :
    ∃ C : ℝ, ∀ᶠ L in atTop, ‖(c.withLength m L).m‖ ≤ C := by
  refine ⟨‖c.m‖,Eventually.of_forall fun L => ?_⟩
  apply le_of_eq
  cases hp : c.per
  · have e : (c.withLength m L).per = false := hp
    simp only [Model.m,e,hp,Bool.false_eq_true,ite_false]
    rfl
  · have e : (c.withLength m L).per = true := hp
    simp [Model.m,e,hp,norm_div,withLength]

theorem exterior_term (c : Model) (m : ℕ → ℕ) (L : ℕ) :
    (c.withLength m L).boundarySlope = c.boundarySlope := rfl

#print axioms localMean.both
#print axioms multiplier_bound
#print axioms exterior_term
end XXZ.StringsIX.Resonance.Model
end
