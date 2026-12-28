import StringsIX.BoundaryNode

/-! Terminal probability at resonance. Both states below are finite XXZ
Gibbs states in the very same number sector. Only absolute moments at
fixed, nonresonant interpolation nodes are required. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Matrix Polynomial Filter Prob
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion.Spin.Pass
open scoped Topology Classical ComplexOrder
set_option maxHeartbeats 1700000

variable {J : Type} [Fintype J] [DecidableEq J] {x : J → ℂ} {D : ℂ[X]} {a : ℂ}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {U : Set ℂ} {v : ℂ} {F : ∀ L, I L → ℂ → ℂ} {γ : ℝ}
  {p d : Sigma I → ℂ}

theorem physical_resonance (hx : Function.Injective x) (hn : D.eval a ≠ 0)
    (m : ℕ → ℕ) (b Δ gl gr φ : ℝ) (r : Bool)
    (X : ∀ L, SectorBasis (I L) L (m L))
    (e : ∀ L, I L → ℝ)
    (he : ∀ᶠ L in atTop, ∀ i, reduced Δ gl gr φ r L *ᵥ vec (X L) i =
      (e L i : ℂ) • vec (X L) i)
    (E : ∀ L, ℂ → Product.Physical L)
    (hs : ∀ᶠ L in atTop, E L a = 0)
    (hp : ∀ᶠ L in atTop, ∀ u v, ∃ f : ℂ[X], f.natDegree < Fintype.card J ∧
      (∀ᶠ z in 𝓝 a, f.eval z = D.eval z * E L z u v) ∧
      ∀ i, f.eval (x i) = D.eval (x i) * E L (x i) u v)
    (nodes : ∀ i, ∃ (gl' gr' φ' : ℝ) (r' : Bool)
      (f : ∀ L, I L → ℝ) (z : ∀ L, I L → ℂ),
      Tendsto (fun L => ∑ j, boltzmann (fun k => -b*f L k) j * ‖z L j‖) atTop (𝓝 0) ∧
      ∀ᶠ L in atTop, ∃ y : SectorBasis (I L) L (m L),
        (∀ j, reduced Δ gl' gr' φ' r' L *ᵥ vec y j = (f L j : ℂ) • vec y j) ∧
        ∀ j, E L (x i) *ᵥ vec y j = z L j • vec y j)
    (hv : v ∈ U) (hF : Control (thermal b e).p F U γ)
    (herr : ∀ᶠ y in large (thermal b e), F y.1 y.2 v = p y - 1)
    {c P : ℂ} (hc : c ≠ 0)
    (hspec : ∀ᶠ L in atTop, ∀ i, ((fun u v => deriv (fun z => E L z u v) a) :
        Product.Physical L) *ᵥ vec (X L) i =
          (c*(p ⟨L,i⟩*d ⟨L,i⟩ - P)) • vec (X L) i) :
    Tendsto d (large (thermal b e)) (𝓝 P) := by
  refine at_resonance hx hn E (fun L => vec (X L)) hs hp ?_ ?_ hv hF herr hc hspec
  · exact Eventually.of_forall fun L i => by simp only [orth,ite_true]
  · intro i
    obtain ⟨gl',gr',φ',r',f,z,ht,hf⟩ := nodes i
    let C := max (bound b 0 Δ gl gr) (bound b 0 Δ gl' gr')
    refine ⟨cost C,fun L => boltzmann (fun k => -b*f L k),z,ht,?_⟩
    filter_upwards [he,hf] with L he' h'
    obtain ⟨y,hy,hz⟩ := h'
    exact ⟨vec y,orth y,expansion (X L) y,hz,gibbs_domination (X L) y (e L) (f L) b Δ
      gl gr φ gl' gr' φ' C r r' (le_max_left ..) (le_max_right ..) he' hy⟩

#print axioms physical_resonance
end XXZ.StringsIX.Boundary
end
