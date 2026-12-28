import AnnalsGibbs.ReorderUniform
import AnnalsGibbs.ReorderPairControl

/-! Proposition 3.2, ordinary levels on a compact regular hyperbolic family.
The product norms, coefficient bounds, exponential rate and the conditional
second moment estimate are conclusions of the preceding arguments. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 1100000

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {d : T → Data M (M+2)} {H C K δ : ℝ} {ρ : Z → Product.State}

variable {I : ℕ → Type} [∀ L, Fintype (I L)]
    {p : ∀ L, I L → ℝ} {x : ∀ L, I L → Reorder.State L}
    {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T} {z : ℕ → Z} {q : ℕ → ℝ}

theorem ordinary_regular {b : Bool} {α r y : T → ℝ}
    (hd : Data.Family d)
    (ha : Continuous α) (hr' : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (α t) (y t)) (hne : ∀ t, r t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy (α t))
    (hv : ∀ t, (d t).v = point (M+1) b (α t) (r t) (y t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hρ : Free ρ C) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hq : ∀ᶠ L in atTop, 0 < q L ∧ δ ≤ q L * Real.sqrt L)
    (hc : ∀ᶠ L in atTop, ((K:ℂ) • (ρ (z L) L * (ρ (z L) L)ᴴ) -
      (q L:ℂ) • density (p L) (x L)).PosSemidef)
    (ho : IsOpen U) (hu : Continuous u)
    (hp : ∀ L i, 0 ≤ p L i) (hs : ∀ L, ∑ i, p L i = 1)
    (hx : ∀ L i, ‖x L i‖ = 1)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, Dense {z : U | (d (u z)).Regular (x L i) (P L i z)}) :
    ∃ γ : ℝ, Control p (fun L i z => P L i z - 1) U γ := by
  obtain ⟨B,_,hb⟩ := operator_compact ha hr' hy h hne
  refine ordinary_of_free (H:=B) hd ?_ hg ?_ hρ hK hδ hq hc ho hu hp hs hx hf hr
  · exact fun t => ⟨b,α t,r t,y t,h t,hne t,hη t,hv t⟩
  intro t L σ i j c l
  rw [hη,hv]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hb t L σ i j c l (0,0) (0,0))

#print axioms ordinary_regular
end XXZ.AnnalsGibbs.Inversion.Reorder
end
