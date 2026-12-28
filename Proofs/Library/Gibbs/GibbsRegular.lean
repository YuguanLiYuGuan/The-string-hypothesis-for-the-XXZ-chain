import AnnalsGibbs.GibbsProbability

/-! Proposition 3.2 for ordinary regular levels. The finite-volume
probabilities below are the normalized exponentials of the sector
eigenvalues of K. H is the free-end exponent on each shorter interval.
The field used in the sector comparison is z L, at the same length L. -/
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

theorem ordinary_gibbs {b : Bool} {α r y : T → ℝ}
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
    (ht : ∀ s o k, 0 < k → Tendsto (fun n => traceNorm (difference (root (H s)) o k n))
      atTop (𝓝 0))
    (hB : 0 < B)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop,
      ‖half (-H (z L) L) * half (K L)‖ ≤ B ∧ ‖half (-K L) * half (H (z L) L)‖ ≤ B)
    (hσ : 0 < σ) (hvar : Tendsto v atTop (𝓝 σ))
    (hclt : Tendsto (fun L => mass (m L) (H (z L) L) *
      Real.sqrt (2 * Real.pi * (L:ℝ) * v L)) atTop (𝓝 1))
    (hp : ∀ᶠ L in atTop, sector L (m L) = ∑ i, ket (x L i))
    (he : ∀ᶠ L in atTop, ∀ i, K L *ᵥ ofLp (x L i) = (e L i : ℂ) • ofLp (x L i))
    (hx : ∀ L i, ‖x L i‖ = 1)
    (ho : IsOpen U) (hu : Continuous u)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hr : ∀ᶠ L in atTop, ∀ i, Dense {w : U | (d (u w)).Regular (x L i) (P L i w)}) :
    ∃ γ : ℝ, Control (fun L => boltzmann (e L)) (fun L i w => P L i w - 1) U γ := by
  have hρ := free hc hh hC (fun s o n k => relative_cut o _ _ _
    (hcut s o n k).1 (hcut s o n k).2) ht
  let D := (B^2)^2
  have hD : 0 < D := by unfold D; positivity
  have hcomp : ∀ᶠ L in atTop, state (K L) ≤ (D:ℂ) • state (H (z L) L) ∧
      state (H (z L) L) ≤ (D:ℂ) • state (K L) := by
    filter_upwards [hk, hb] with L hK hF
    exact relative_bound (half_sq hK) (half_sq (hh _ _))
      (partition_pos hK) (partition_pos (hh _ _)) (relative_boundary _ _ hF.1 hF.2)
  obtain ⟨δ,hδ,hq⟩ := lower_mass (H:=fun L => H (z L) L) hσ hvar hclt hD
    (hcomp.mono fun _ hL => hL.2)
  refine ordinary_regular (z:=z) (x:=x) hd ha hr' hy h hne hη hv hg hρ hD.le hδ hq ?_
    ho hu (fun L => boltzmann_nonneg _) (fun L => sum_boltzmann _) hx hf hr
  filter_upwards [hk,hcomp,hp,he] with L hK hL hP hE
  rw [root_eq _ (hh _ _)]
  exact Matrix.le_iff.mp ((conditional hK hP hE (hx L)).trans hL.1)

#print axioms ordinary_gibbs
end XXZ.AnnalsGibbs.Gibbs
end
