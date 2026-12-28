import StringsIX.CenterBoth

/-! Only one of the two adjoints is used for each passage. All bounds
are tested at freely tilted fields tending to the limiting field. -/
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


theorem negligible_finset {ι : Type} {J : ℕ → Type} [∀ L, Fintype (J L)]
    {w : Weights J} {A : ι → ∀ L, J L → ℂ}
    (s : Finset ι) (h : ∀ j ∈ s, Negligible w (A j)) :
    Negligible w (fun L i => ∑ j ∈ s, A j L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold Negligible
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

def short (b z Δ : ℝ) (A : Product.State) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 z) → ∃ K : ℝ, ∀ᶠ L : ℕ in atTop,
    weighted (Gibbs.root (freeExponent b (s L) Δ) L) (A L) ≤ K

def diag (c : Model) (m : ℕ → ℕ)
    (V : ∀ L, Reorder.Fusion.Selection.Frame L (m L))
    (A : Product.State) (L : ℕ) (i : Sector L (m L)) :=
  let h := c.withLength m L
  h.element (V L) i (h.sectorPart (A L))

theorem short.one {A : Product.State} (h : short b z Δ A) (c : Model)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    Negligible (Boundary.thermal b E) (c.diag m V A) := by
  refine Negligible.of_majorant
    (q:=fun L i => ‖Reorder.op (A L) (liftVector (spinBasis (V L) i))‖) ?_
    (Eventually.of_forall fun L i => (c.withLength m L).estimate_full (V L) i (A L))
  refine sum_return (eigen:=fun L => spinBasis (V L)) (m:=m) (φ:=φ)
    hν hν' ht hz he A 0 ?_
  intro s hs
  obtain ⟨K,hK⟩ := h s hs
  refine ⟨|K|,?_⟩
  filter_upwards [hK,eventually_ge_atTop 1] with L hL ht'
  rw [pow_zero,mul_one]
  exact hL.trans ((le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg _)
    (by exact_mod_cast ht')))

theorem short.two {A Y : Product.State}
    (hA : short b z Δ (fun L => (A L)ᴴ)) (hY : short b z Δ Y) (c : Model)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :
    Negligible (Boundary.thermal b E) (c.diag m V (fun L => A L * Y L)) := by
  have ht' := two_returns (eigen:=fun L => spinBasis (V L)) (m:=m) (φ:=φ)
    hν hν' ht hz he A Y 0 (by
      intro s hs
      obtain ⟨K,hK⟩ := hA s hs
      obtain ⟨I,hI⟩ := hY s hs
      refine ⟨K+I,?_⟩
      filter_upwards [hK,hI] with L hk hi
      rw [pow_zero,mul_one]
      exact add_le_add hk hi)
  apply ht'.congr'
  filter_upwards with L
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = boltzmann (fun k => -b*E L k) i * ‖(c.withLength m L).element (V L) i
    ((c.withLength m L).sectorPart (A L * Y L))‖
  exact congrArg (fun x : ℂ => boltzmann (fun k => -b*E L k) i * ‖x‖)
    ((c.withLength m L).element_full (V L) i (A L * Y L)).symm

#print axioms short.one
#print axioms short.two
#print axioms negligible_finset
end XXZ.StringsIX.Resonance.Model
end
