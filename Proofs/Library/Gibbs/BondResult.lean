import AnnalsGibbs.BondContinuous
import AnnalsGibbs.GibbsResult

/-! Applications to the finite XXZ chain. The clustering statement
is still a hypothesis, as are the local probability asymptotics and
the spectral assumptions in the ordinary case. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

open Filter WithLp Inversion Inversion.Reorder
open scoped Topology MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm ScalarQuotient

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {coupling z Δ gL gR : Z → ℝ} {b : Bool} {a r y : T → ℝ}

theorem xxz_free (hb : Continuous coupling) (hz : Continuous z) (hΔ : Continuous Δ)
    (ht : ∀ s o k, 0 < k → Clustering (freeExponent (coupling s) (z s) (Δ s)) o k) :
    ∃ C : ℝ, Free (fun t => root (freeExponent (coupling t) (z t) (Δ t))) C := by
  obtain ⟨C,hC⟩ := compact_size hb hz hΔ
  exact ⟨_,free_chain (H:=fun s => freeExponent (coupling s) (z s) (Δ s))
    (free_continuous hb hz hΔ) (fun _ => free_self _ _ _)
    (fun s o n k => free_cut _ _ _ o n k (hC s)) ht⟩

theorem xxz_interval (hb : Continuous coupling) (hz : Continuous z) (hΔ : Continuous Δ)
    (ha : Continuous a) (hx : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b (a t) (y t)) (hne : ∀ t, r t ≠ 0)
    (ht : ∀ s o k, 0 < k → Clustering (freeExponent (coupling s) (z s) (Δ s)) o k) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t s (l d k : ℕ) (dir o : Bool) (i j : Coord (M+1)),
      let A := ScalarQuotient.entry (M+1) (anisotropy (a t))
        (point (M+1) b (a t) (r t) (y t)) (order o d) i j
      let R := root (freeExponent (coupling s) (z s) (Δ s))
      freeNorm R (insertAt dir l k A) + freeNorm R (insertAt dir l k A)ᴴ ≤
        B * Real.exp (-γ*d) := by
  obtain ⟨C,hC⟩ := compact_size hb hz hΔ
  exact interval_chain (H:=fun s => freeExponent (coupling s) (z s) (Δ s))
    ha hx hy h hne (free_continuous hb hz hΔ) (fun _ => free_self _ _ _)
    (fun s o n k => free_cut _ _ _ o n k (hC s)) ht

theorem xxz_terminal {α : ℝ} {q : ℕ} (ha : (M+2:ℝ)*α = q*Real.pi)
    (hb : Continuous coupling) (hz : Continuous z) (hΔ : Continuous Δ)
    (hx : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (ht : ∀ s o k, 0 < k → Clustering (freeExponent (coupling s) (z s) (Δ s)) o k) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t s n o (i j : Fin (M+1)),
      let w := point (M+1) b α (r t) (y t)
      let A := ((Complex.sinh w)^n)⁻¹ • Pass.row M (anisotropy α) (w+anisotropy α) (order o n) i j
      let R := root (freeExponent (coupling s) (z s) (Δ s))
      freeNorm R A + freeNorm R Aᴴ ≤ B * Real.exp (-γ*n) := by
  obtain ⟨C,hC⟩ := compact_size hb hz hΔ
  exact terminal_chain (H:=fun s => freeExponent (coupling s) (z s) (Δ s))
    ha hx hy h hne (free_continuous hb hz hΔ) (fun _ => free_self _ _ _)
    (fun s o n k => free_cut _ _ _ o n k (hC s)) ht

variable {d : T → Data M (M+2)} {σ : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {e : ∀ L, I L → ℝ} {x : ∀ L, I L → Reorder.State L}
  {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T} {s : ℕ → Z}
  {m : ℕ → ℕ} {v : ℕ → ℝ}

theorem xxz_ordinary {c : ℕ → ℝ}
    (hb : Continuous coupling) (hz : Continuous z) (hΔ : Continuous Δ)
    (hl : Continuous gL) (hr : Continuous gR)
    (hd : Data.Family d)
    (ha : Continuous a) (hx : Continuous r) (hy : Continuous y)
    (h : ∀ t, Valid (M+1) b (a t) (y t)) (hne : ∀ t, r t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy (a t))
    (hv : ∀ t, (d t).v = point (M+1) b (a t) (r t) (y t))
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (ht : ∀ t o k, 0 < k → Clustering (freeExponent (coupling t) (z t) (Δ t)) o k)
    (hσ : 0 < σ) (hvar : Tendsto v atTop (𝓝 σ))
    (hclt : Tendsto (fun L => mass (m L) (freeExponent (coupling (s L)) (z (s L)) (Δ (s L)) L) *
      Real.sqrt (2 * Real.pi * (L:ℝ) * v L)) atTop (𝓝 1))
    (hp : ∀ᶠ L in atTop, sector L (m L) = ∑ i, ket (x L i))
    (he : ∀ᶠ L in atTop, ∀ i,
      exponent (coupling (s L)) (z (s L)) (Δ (s L)) (gL (s L)) (gR (s L)) (φ L) periodic L *ᵥ
        ofLp (x L i) = ((e L i + c L : ℝ):ℂ) • ofLp (x L i))
    (hn : ∀ L i, ‖x L i‖ = 1)
    (ho : IsOpen U) (hu : Continuous u)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hdense : ∀ᶠ L in atTop, ∀ i, Dense {w : U | (d (u w)).Regular (x L i) (P L i w)}) :
    ∃ γ : ℝ, Control (fun L => boltzmann (e L)) (fun L i w => P L i w - 1) U γ := by
  obtain ⟨C,hC⟩ := compact_bound hb hz hΔ hl hr
  exact ordinary_chain (H:=fun t => freeExponent (coupling t) (z t) (Δ t))
    (K:=fun L => exponent (coupling (s L)) (z (s L)) (Δ (s L))
      (gL (s L)) (gR (s L)) (φ L) periodic L)
    (C:=C) (B:=C) (z:=s) hd ha hx hy h hne hη hv hg (free_continuous hb hz hΔ)
    (fun _ => free_self _ _ _) (fun t o n k => free_cut _ _ _ o n k
      ((le_bound _ _ _ _ _).trans (hC t))) ht
    (Eventually.of_forall fun _ => exponent_self _ _ _ _ _ _ _ _)
    (Eventually.of_forall fun L => boundary_local _ _ _ _ _ _ _ _ (hC (s L)))
    hσ hvar hclt hp he hn ho hu hf hdense

#print axioms xxz_free
#print axioms xxz_interval
#print axioms xxz_terminal
#print axioms xxz_ordinary
end XXZ.AnnalsGibbs.Gibbs.Bond
end
