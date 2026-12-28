import AnnalsGibbs.GibbsCluster
import AnnalsGibbs.GibbsDynamics
import AnnalsGibbs.GibbsTensor

/-! Comparison for a cut and for changed end terms, using the norm
of the local perturbation after evolution in imaginary time. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Filter WithLp Inversion Inversion.Reorder
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 1100000

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {d : T → Data M (M+2)} {C B σ : ℝ}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {e : ∀ L, I L → ℝ} {x : ∀ L, I L → Reorder.State L}
  {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T} {z : ℕ → Z}
  {K : Product.State} {H : Z → Product.State} {m : ℕ → ℕ} {v : ℕ → ℝ}

theorem cut_evolution {n k : ℕ} (o : Bool) (A : Product.Physical n) (D : Product.Physical k)
    (F : Product.Physical (n+k))
    (h : ∀ w ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹, ‖interaction (splitExponent o A D) F w‖ ≤ C) :
    ‖Product.join o (half (-A)) (half (-D)) * half F‖ ≤ Real.exp (C/2) ∧
    ‖half (-F) * Product.join o (half A) (half D)‖ ≤ Real.exp (C/2) := by
  simpa only [neg_split, half_split] using half_comparison _ _ h

theorem ordinary_evolution {c : ℕ → ℝ} {b : Bool} {α r y : T → ℝ}
    (hd : Data.Family d)
    (ha : Continuous α) (hr' : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (α t) (y t)) (hne : ∀ t, r t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy (α t))
    (hv : ∀ t, (d t).v = point (M+1) b (α t) (r t) (y t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, ∀ w ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹,
      ‖interaction (splitExponent o (H s n) (H s k)) (H s (n+k)) w‖ ≤ C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop, ∀ w ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹,
      ‖interaction (H (z L) L) (K L) w‖ ≤ B)
    (hσ : 0 < σ) (hvar : Tendsto v atTop (𝓝 σ))
    (hclt : Tendsto (fun L => mass (m L) (H (z L) L) *
      Real.sqrt (2 * Real.pi * (L:ℝ) * v L)) atTop (𝓝 1))
    (hp : ∀ᶠ L in atTop, sector L (m L) = ∑ i, ket (x L i))
    (he : ∀ᶠ L in atTop, ∀ i, K L *ᵥ ofLp (x L i) = ((e L i + c L : ℝ):ℂ) • ofLp (x L i))
    (hx : ∀ L i, ‖x L i‖ = 1)
    (ho : IsOpen U) (hu : Continuous u)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, Dense {w : U | (d (u w)).Regular (x L i) (P L i w)}) :
    ∃ γ : ℝ, Control (fun L => boltzmann (e L)) (fun L i w => P L i w - 1) U γ := by
  exact ordinary_cluster hd ha hr' hy h hne hη hv hg hc hh
    (Real.exp_pos (C/2)) (fun s o n k => cut_evolution o _ _ _ (hcut s o n k)) ht
    (Real.exp_pos (B/2)) hk (hb.mono fun _ hw => half_comparison _ _ hw)
    hσ hvar hclt hp he hx ho hu hf hr

#print axioms cut_evolution
#print axioms ordinary_evolution
end XXZ.AnnalsGibbs.Gibbs
end
