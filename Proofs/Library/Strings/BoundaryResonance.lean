import StringsIX.BoundaryProbability
import StringsIX.BoundaryState
import StringsIX.BoundaryDiagonal

/-! §5, final step of (Pconv) at resonance. Transfer estimates are
sampled at finitely many fixed nodes. The conditional state may change
with the node. The vectors at the limiting boundary need only converge. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Matrix Finset Polynomial Filter Prob AnnalsGibbs.Inversion
open scoped Topology Classical ComplexOrder
set_option maxHeartbeats 1200000
variable {J : Type} [Fintype J] [DecidableEq J] {x : J → ℂ} {D : ℂ[X]} {a : ℂ}
  {I H : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Fintype (H L)] {w : Weights I}
  {U : Set ℂ} {v : ℂ} {F : ∀ L, I L → ℂ → ℂ} {γ : ℝ}
  {p b : Sigma I → ℂ}

theorem at_resonance (hx : Function.Injective x) (hn : D.eval a ≠ 0)
    (E : ∀ L, ℂ → Matrix (H L) (H L) ℂ)
    (ψ : ∀ L, I L → H L → ℂ)
    (hs : ∀ᶠ L in atTop, E L a = 0)
    (hp : ∀ᶠ L in atTop, ∀ u v, ∃ f : ℂ[X], f.natDegree < Fintype.card J ∧
      (∀ᶠ z in 𝓝 a, f.eval z = D.eval z * E L z u v) ∧
      ∀ i, f.eval (x i) = D.eval (x i) * E L (x i) u v)
    (hψ : ∀ᶠ L in atTop, ∀ i, star (ψ L i) ⬝ᵥ ψ L i = 1)
    (nodes : ∀ i, ∃ (C : ℝ) (q : ∀ L, I L → ℝ) (d : ∀ L, I L → ℂ),
      Tendsto (fun L => ∑ j, q L j * ‖d L j‖) atTop (𝓝 0) ∧
      ∀ᶠ L in atTop, ∃ y : I L → H L → ℂ,
        (∀ j k, star (y j) ⬝ᵥ y k = if j=k then 1 else 0) ∧
        (∀ k, (∑ j, (star (y j) ⬝ᵥ ψ L k) • y j) = ψ L k) ∧
        (∀ j, E L (x i) *ᵥ y j = d L j • y j) ∧
        ((C:ℂ) • rho (q L) y - rho (w.p L) (ψ L)).PosSemidef)
    (hv : v ∈ U) (hF : Control w.p F U γ)
    (herr : ∀ᶠ y in large w, F y.1 y.2 v = p y - 1)
    {c P : ℂ} (hc : c ≠ 0)
    (hspec : ∀ᶠ L in atTop, ∀ i, ((fun u v => deriv (fun z => E L z u v) a) :
        Matrix (H L) (H L) ℂ) *ᵥ ψ L i =
          (c*(p ⟨L,i⟩*b ⟨L,i⟩ - P)) • ψ L i) :
    Tendsto b (large w) (𝓝 P) := by
  let S := fun L => diagonal (w.pos L) (ψ L)
  have ht : ∀ i, Tendsto (fun L => S L (E L (x i))) atTop (𝓝 0) := by
    intro i
    obtain ⟨C,q,d,hq,hy⟩ := nodes i
    have hq' := hq.const_mul C
    rw [mul_zero] at hq'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq'
    · exact Eventually.of_forall fun _ => apply_nonneg _ _
    filter_upwards [hy] with L h
    obtain ⟨y,h₁,h₂,h₃,h₄⟩ := h
    exact diagonal_bound (w.pos L) h₂ h₃ (sector_weights h₁ h₄)
  refine Qprime w hv hF herr hc _ (interpolate_limit hx hn E S hs hp ht) ?_
  filter_upwards [hψ,hspec] with L hL hL'
  exact (diagonal_eq (w.pos L) hL hL').symm.le

#print axioms at_resonance
end XXZ.StringsIX.Boundary
end
