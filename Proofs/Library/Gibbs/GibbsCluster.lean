import AnnalsGibbs.GibbsRegular
import AnnalsGibbs.GibbsCovariance

/-! A field term constant within each particle-number sector is removed
from the conditional probabilities. The Gibbs estimate at a fixed
parameter now follows from bounds on two centred insertions. -/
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

theorem ordinary_cluster {c : ℕ → ℝ} {b : Bool} {α r y : T → ℝ}
    (hd : Data.Family d)
    (ha : Continuous α) (hr' : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (α t) (y t)) (hne : ∀ t, r t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy (α t))
    (hv : ∀ t, (d t).v = point (M+1) b (α t) (r t) (y t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hC : 0 < C)
    (hcut : ∀ s o n k,
      ‖Product.join o (half (-H s n)) (half (-H s k)) * half (H s (n+k))‖ ≤ C ∧
      ‖half (-H s (n+k)) * Product.join o (half (H s n)) (half (H s k))‖ ≤ C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k)
    (hB : 0 < B)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop,
      ‖half (-H (z L) L) * half (K L)‖ ≤ B ∧ ‖half (-K L) * half (H (z L) L)‖ ≤ B)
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
  have hlim : ∀ s o k, 0 < k → Tendsto (fun n => traceNorm (difference (root (H s)) o k n))
      atTop (𝓝 0) := fun s o k hpos =>
    refresh_limit (hh s) (variance_limit (ht s o k hpos))
  have hres := ordinary_gibbs (e:=fun L i => e L i + c L) hd ha hr' hy h hne hη hv hg hc hh
    hC hcut hlim hB hk hb hσ hvar hclt hp he hx ho hu hf hr
  have heq : (fun L => boltzmann (fun i => e L i + c L)) = (fun L => boltzmann (e L)) :=
    funext fun L => boltzmann_shift (e L) (c L)
  rw [heq] at hres
  exact hres

#print axioms ordinary_cluster
end XXZ.AnnalsGibbs.Gibbs
end
