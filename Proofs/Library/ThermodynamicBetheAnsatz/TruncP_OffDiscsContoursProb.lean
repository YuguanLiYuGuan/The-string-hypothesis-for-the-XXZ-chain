import AnnalsGibbs.ClaudeTBATrunc9
import AnnalsGibbs.ClaudeTBACheckE

/-!
The common contours with probability tending to one (13b_precision.tex:205-250 and 312-350), Δ ≥ 1.

`OffDiscs.contours` is applied along the filter `Raw.likely` of the pairs (L,ω).  A property holds eventually along this filter if
and only if the probability of its failure tends to zero.  The weak convergence of the measures of the roots in probability is
Theorem A(i), `Lim.thmA_isotropic` and `Lim.thmA_easyAxis`; the hypotheses are the hypotheses of these theorems.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis Raw
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {K : Set ℂ} {h : ℕ → ℝ} {γ : ℝ}

/-- A deterministic limit is a limit along `likely`. -/
theorem likely_fst {α : Type*} {X : ℕ → α} {G : Filter α} (hX : Tendsto X atTop G) :
    Tendsto (fun a : Σ L, Ω L => X a.1) (likely ℙ) G := fun S hS => by
  change Tendsto (fun L => ℙ L {ω | ¬ X L ∈ S}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hX hS] with L hL
  have e : {ω : Ω L | ¬ X L ∈ S} = ∅ := eq_empty_of_forall_notMem fun ω h' => h' hL
  rw [e, measure_empty]

/-- If the number of the roots divided by rL converges in probability, it is at most C₁L with probability tending to one. -/
theorem likely_count (e : Ends) {n : ∀ L, Ω L → ℕ} {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) :
    ∀ᶠ a : Σ L, Ω L in likely ℙ, (n a.1 a.2 : ℝ) ≤ (ν + 1) * e.r * a.1 := by
  have h1 := tendsto_likely ℙ (X := fun L ω => (n L ω : ℝ) / (e.r * L : ℕ)) hν
  have hr : (0:ℝ) < e.r := by exact_mod_cast e.r_pos
  filter_upwards [h1.eventually_le_const (show ν < ν + 1 by linarith),
    (likely_fst ℙ (X := fun L => L) tendsto_id).eventually_gt_atTop 0] with a h2 h3
  have h4 : (0:ℝ) < (e.r * a.1 : ℕ) := by push_cast; exact mul_pos hr (by exact_mod_cast h3)
  rw [div_le_iff₀ h4] at h2
  push_cast at h2
  linarith

/-- **The common contours in probability.**  The statement of `OffDiscs.contours` for random points: for every c < γ, ε > 0 and
small r₀, the probability that there are discs with generic radii and all properties of the paper tends to one, and so does the
probability of the statement at the second scale. -/
theorem OffDiscs.contours_prob {ι : (Σ L, Ω L) → Type*} [∀ a, Fintype (ι a)] {p : ∀ a, ι a → ℂ}
    {P : (Σ L, Ω L) → ℝ → ℂ → Prop} (H : OffDiscs (likely ℙ) (fun a => a.1) (fun a => bL (h a.1) a.1) p K γ P)
    (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {C₀ : ℝ}
    (hN : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι ⟨L, ω⟩) : ℝ) ≤ C₀ * L}) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) (hcγ : c < γ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r₀ in 𝓝[>] (0:ℝ),
    (∀ C : ℝ, Tendsto (fun L => ℙ L {ω | ¬ ∃ S : Discs (p ⟨L, ω⟩) L (√(L / bL (h L) L)) (Real.exp (-2 * bL (h L) L)) r₀,
      S.Generic ∧ (∀ w ∈ K, w ∉ interior S.E → P ⟨L, ω⟩ (Real.exp (-(c * L))) w) ∧
      (S.marked.card : ℝ) ≤ ε * L ∧ ∑ D ∈ S.marked, diam D ≤ ε ∧
      (∀ x₀, (∃ x ∈ Ioo x₀ (x₀ + ε), ∀ z ∈ S.E, z.re ≠ x) ∧ ∃ y ∈ Ioo x₀ (x₀ + ε), ∀ z ∈ S.E, z.im ≠ y) ∧
      ∀ z, Disjoint (connectedComponentIn S.E z) S.dil →
        diam (connectedComponentIn S.E z) + C * Real.exp (-(c * L)) ≤ Real.exp (-h L)}) atTop (𝓝 0)) ∧
    ∀ (s : ℕ) (c₂ : ℝ), 0 < c₂ → Tendsto (fun L => ℙ L {ω | ¬
      ∀ (S : Discs (p ⟨L, ω⟩) L (√(L / bL (h L) L)) (Real.exp (-2 * bL (h L) L)) r₀) (z₀ : ℂ),
        Disjoint (connectedComponentIn S.E z₀) S.dil → (S.inC z₀).card ≤ s →
        ∃ ρ' : ι ⟨L, ω⟩ → ℝ, (∀ i, ρ' i ∈ Ico (Real.exp (-(c₂ * L))) (2 * Real.exp (-(c₂ * L)))) ∧
          (∀ i j, p ⟨L, ω⟩ i = p ⟨L, ω⟩ j → ρ' i = ρ' j) ∧ Gen (S.inC z₀) (p ⟨L, ω⟩) ρ' ∧
          S.small z₀ ρ' ⊆ connectedComponentIn S.E z₀ ∧
          (∀ z, diam (connectedComponentIn (S.small z₀ ρ') z) ≤ 4 * s * Real.exp (-(c₂ * L))) ∧
          ∀ w ∈ K, w ∈ connectedComponentIn S.E z₀ \ interior (S.small z₀ ρ') →
            P ⟨L, ω⟩ (Real.exp (-((c - 2 * s * c₂) * L))) w}) atTop (𝓝 0) :=
  H.contours (h := fun a : Σ L, Ω L => h a.1) (likely_fst ℙ tendsto_id) (likely_fst ℙ hh)
    (likely_fst ℙ (X := fun L => h L / L) hh') (C₀ := C₀) hN hc hcγ hε

section Rows
variable [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (ℙ L)] {ι' : (Σ L, Ω L) → Type*} [∀ a, Fintype (ι' a)]
  (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0))
include hh hh'

/-- **Common contours at Δ = 1 in probability**, from (3.15).  Under the hypotheses of `Lim.thmA_isotropic` the conclusion of
`common_isotropic` holds along `likely`, hence `OffDiscs.contours_prob`, for a compact set K in Re w ≠ 0, |Im w| < 1, N rows and
further random points p', at most C₂L with probability tending to one. -/
theorem common_isotropic_prob {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes (l z b) (T z b)) I) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB lineHeights ℙ I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1)
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < 1) (N : ℕ) (p' : ∀ a : Σ L, Ω L, ι' a → ℂ) {C₂ : ℝ}
    (hp' : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι' ⟨L, ω⟩) : ℝ) ≤ C₂ * L}) atTop (𝓝 0)) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (C₀ γ : ℝ), 0 < γ ∧
      (∀ a i, ∃ σ ∈ shifts 1 N, Qline (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a u, (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts 1 N, analyticOrderAt (fun z => Qline (r a.1 a.2) (z + σ)) u) ∧
      Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (Fin (k ⟨L, ω⟩) ⊕ ι' ⟨L, ω⟩) : ℝ) ≤ C₀ * L}) atTop (𝓝 0) ∧
      OffDiscs (likely ℙ) (fun a => a.1) (fun a => bL (h a.1) a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε w =>
        ∀ j, 1 ≤ j → j ≤ N → ∀ i k, (i = 1 ∧ k = j+1) ∨ (i = 0 ∧ k = j+2) →
          ArcSums (e.h id (fun _ => 1) Complex.I a.1) (Qline (r a.1 a.2)) 1 ε (w + rowSh 1 j) i k :=
  common_isotropic (F := likely ℙ) (n := fun a : Σ L, Ω L => a.1) (h := fun a => h a.1) (likely_fst ℙ tendsto_id)
    (likely_fst ℙ hh) (likely_fst ℙ (X := fun L => h L / L) hh') (hl z b) (hT z b) e (fun a => r a.1 a.2)
    (likely_count ℙ e hν) (fun f => tendsto_likely ℙ fun _ hε => (thmA_isotropic hl hT hz hd hI e ℙ r hr hν h315).2.2.2 f hε)
    hK hK0 N p' hp'

/-- **Common contours for Δ > 1 in probability**, from (3.15), as `common_isotropic_prob`, with the hypotheses of
`Lim.thmA_easyAxis`, for a compact set K in Re w ∉ πℤ, |Im w| < t = arcosh Δ, that lies in one period a₀ < Re w < a₀ + 2π. -/
theorem common_easyAxis_prob {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) ℙ I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, Real.sin w.re ≠ 0 ∧ |w.im| < Real.arcosh Δ) {a₀ : ℝ}
    (hKa : ∀ w ∈ K, w.re ∈ Ioo a₀ (a₀ + 2*π)) (N : ℕ) (p' : ∀ a : Σ L, Ω L, ι' a → ℂ) {C₂ : ℝ}
    (hp' : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι' ⟨L, ω⟩) : ℝ) ≤ C₂ * L}) atTop (𝓝 0)) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (C₀ γ : ℝ), 0 < γ ∧
      (∀ a i, ∃ σ ∈ shifts (Real.arcosh Δ) N, Qcirc (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.re ∈ Ico a₀ (a₀ + 2*π)},
        (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts (Real.arcosh Δ) N, analyticOrderAt (fun z => Qcirc (r a.1 a.2) (z + σ)) u) ∧
      Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (Fin (k ⟨L, ω⟩) ⊕ ι' ⟨L, ω⟩) : ℝ) ≤ C₀ * L}) atTop (𝓝 0) ∧
      OffDiscs (likely ℙ) (fun a => a.1) (fun a => bL (h a.1) a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε w =>
        ∀ j, 1 ≤ j → j ≤ N → ∀ i k, (i = 1 ∧ k = j+1) ∨ (i = 0 ∧ k = j+2) →
          ArcSums (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (Qcirc (r a.1 a.2)) (Real.arcosh Δ) ε
            (w + rowSh (Real.arcosh Δ) j) i k :=
  common_easyAxis (F := likely ℙ) (n := fun a : Σ L, Ω L => a.1) (h := fun a => h a.1) (likely_fst ℙ tendsto_id)
    (likely_fst ℙ hh) (likely_fst ℙ (X := fun L => h L / L) hh') hΔ (hl z b) (hT z b) rfl e (fun a => r a.1 a.2)
    (likely_count ℙ e hν) (fun f => tendsto_likely ℙ fun _ hε => (thmA_easyAxis hΔ hl hT hz hd hI e ℙ r hr hν h315).2.2.2 f hε)
    hK hK0 hKa N p' hp'

end Rows

#print axioms OffDiscs.contours_prob
#print axioms common_isotropic_prob
#print axioms common_easyAxis_prob

end XXZ.AnnalsGibbs.TBA.Trunc
end
