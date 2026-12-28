import AnnalsGibbs.GibbsTerminal
import AnnalsGibbs.GibbsChain
import AnnalsGibbs.TerminalDecay

/-! End results with local bond data in place of the comparison
hypotheses. Spectral and thermodynamic assumptions are explicit. -/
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

theorem ordinary_chain {c : ℕ → ℝ} {b : Bool} {α r y : T → ℝ}
    (hd : Data.Family d)
    (ha : Continuous α) (hr' : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (α t) (y t)) (hne : ∀ t, r t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy (α t))
    (hv : ∀ t, (d t).v = point (M+1) b (α t) (r t) (y t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop, LocalCut (H (z L) L) (K L) B)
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
  exact ordinary_evolution hd ha hr' hy h hne hη hv hg hc hh
    (fun s o n k => (hcut s o n k).bound) ht hk (hb.mono fun _ hw => hw.bound)
    hσ hvar hclt hp he hx ho hu hf hr

open Product PassNorm ScalarQuotient

omit [CompactSpace Z] in
theorem free_chain
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k) :
    Free (fun z => root (H z)) ((Real.exp (uniformCost C / 2)^2)^2) := by
  have hrel := fun s o n k => cut_evolution o _ _ _ (hcut s o n k).bound
  exact free hc hh (Real.exp_pos _) (fun s o n k => relative_cut o _ _ _
    (hrel s o n k).1 (hrel s o n k).2) (fun s o k hk =>
      refresh_limit (hh s) (variance_limit (ht s o k hk)))

variable {b : Bool} {a r y : T → ℝ}

theorem interval_chain
    (ha : Continuous a) (hx : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b (a t) (y t)) (hne : ∀ t, r t ≠ 0)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t z (l d k : ℕ) (dir o : Bool) (i j : Coord (M+1)),
      let A := ScalarQuotient.entry (M+1) (anisotropy (a t)) (point (M+1) b (a t) (r t) (y t)) (order o d) i j
      freeNorm (root (H z)) (insertAt dir l k A) + freeNorm (root (H z)) (insertAt dir l k A)ᴴ ≤
        B * Real.exp (-γ*d) := by
  exact all_interval_gibbs ha hx hy h hne hc hh (fun s o n k => (hcut s o n k).bound) ht

theorem terminal_chain {α : ℝ} {q : ℕ} (ha : (M+2:ℝ)*α = q*Real.pi)
    (hx : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t z n o (i j : Fin (M+1)),
      let w := point (M+1) b α (r t) (y t)
      let A := ((Complex.sinh w)^n)⁻¹ • Pass.row M (anisotropy α) (w+anisotropy α) (order o n) i j
      freeNorm (root (H z)) A + freeNorm (root (H z)) Aᴴ ≤ B * Real.exp (-γ*n) :=
  Terminal.compact_row_decay ha hx hy h hne (free_chain hc hh hcut ht)

#print axioms ordinary_chain
#print axioms free_chain
#print axioms interval_chain
#print axioms terminal_chain
end XXZ.AnnalsGibbs.Gibbs
end
