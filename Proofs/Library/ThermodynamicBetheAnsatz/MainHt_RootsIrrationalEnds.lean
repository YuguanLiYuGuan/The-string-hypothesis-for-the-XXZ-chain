import AnnalsGibbs.ClaudeTBAMainHb
import AnnalsGibbs.ClaudeTBAThmR

/-!
The weak convergence of the root measures with boundary terms that depend on the length, `Bdry`: the limits of the edge factors
(2.7), and the theorems of `ClaudeTBAThmA` (Δ ≥ 1), `ClaudeTBAThmI` and `ClaudeTBAThmR` (0 < Δ < 1) for such boundary terms, with
the same proofs.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Main
open Axis Lim Plane Smooth Seg Ang
open scoped LogQuad

/-! ### The edge factors -/

/-- A sequence whose moduli are taken from two sequences with the same normalized limit has this limit. -/
theorem lg_two {N : ℕ → ℕ} {a : Bool → ℕ → ℂ} {c : ℕ → ℂ} {x : ℝ}
    (ha : ∀ b, (∀ L, a b L ≠ 0) ∧ Tendsto (fun L => Seg.lg (N L) (a b L)) atTop (𝓝 x)) (h : ∀ L, ∃ b, ‖c L‖ = ‖a b L‖) :
    (∀ L, c L ≠ 0) ∧ Tendsto (fun L => Seg.lg (N L) (c L)) atTop (𝓝 x) := by
  refine ⟨fun L => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := h L
    rw [← norm_pos_iff, hb]; exact norm_pos_iff.2 ((ha b).1 L)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 (ha false).2) ε hε, (Metric.tendsto_nhds.1 (ha true).2) ε hε] with L h1 h2
    obtain ⟨b, hb⟩ := h L
    have h3 : Seg.lg (N L) (c L) = Seg.lg (N L) (a b L) := by unfold Seg.lg; rw [hb]
    rw [h3]; cases b <;> assumption

theorem Bdry.tendsto_rL (e : Bdry) : Tendsto (fun L : ℕ => e.r * L) atTop atTop := tendsto_id.const_mul_atTop' e.r_pos

/-- At every length the factors have the moduli of one of two boundary terms that do not depend on the length. -/
theorem ends_ref (e : Bdry) (L : ℕ) : ∃ b, ∀ (s c : ℂ → ℂ) (η : ℂ) (i : ℕ) (w : ℂ),
    ‖(e.toEnds L).c₀ s c η i w‖ = ‖((e.ref b).toEnds 0).c₀ s c η i w‖ ∧
      ‖Edge.fac s c η (e.toEnds L) i w‖ = ‖Edge.fac s c η ((e.ref b).toEnds 0) i w‖ := by
  cases e with
  | periodic φ => exact ⟨false, fun s c η i w => ⟨(Regime.norm_twist _ i).trans (Regime.norm_twist _ i).symm,
      (Regime.norm_twist _ i).trans (Regime.norm_twist _ i).symm⟩⟩
  | opened gm gp rev => exact ⟨rev L, fun s c η i w => ⟨rfl, rfl⟩⟩

theorem c₀_lim (e : Bdry) {s c : ℂ → ℂ} {η : ℂ} (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hs0 : s 0 = 0)
    (hc0 : c 0 ≠ 0) (hs1 : ∃ v, s v ≠ 0) (l : ℕ) : ∀ᵐ p : ℝ × ℝ, (∀ L, (e.toEnds L).c₀ s c η l (wL p) ≠ 0) ∧
      Tendsto (fun L => Seg.lg ((e.r * L : ℕ) : ℝ) ((e.toEnds L).c₀ s c η l (wL p))) atTop (𝓝 0) := by
  have h := fun b => ((e.ref b).toEnds 0).c₀_ae (η := η) hs hc hs0 hc0 hs1 l
  filter_upwards [h false, h true] with p h1 h2
  refine lg_two (a := fun b _ => ((e.ref b).toEnds 0).c₀ s c η l (wL p)) (fun b => ⟨fun _ => ?_, edge_fixed e.tendsto_rL _⟩)
    fun L => ?_
  · cases b
    exacts [h1, h2]
  · obtain ⟨b, hb⟩ := ends_ref e L
    exact ⟨b, (hb s c η l _).1⟩

theorem fac_lim (e : Bdry) (η : ℂ) (i : ℕ) : ∀ᵐ p : ℝ × ℝ,
    (∀ L, Edge.fac Complex.sinh Complex.cosh η (e.toEnds L) i (wL p) ≠ 0) ∧
      Tendsto (fun L => Seg.lg ((e.r * L : ℕ) : ℝ) (Edge.fac Complex.sinh Complex.cosh η (e.toEnds L) i (wL p))) atTop (𝓝 0) := by
  have h := fun b => Edge.fac_ae ((e.ref b).toEnds 0) η i
  filter_upwards [h false, h true] with p h1 h2
  refine lg_two (a := fun b _ => Edge.fac Complex.sinh Complex.cosh η ((e.ref b).toEnds 0) i (wL p))
    (fun b => ⟨fun _ => ?_, edge_fixed e.tendsto_rL _⟩) fun L => ?_
  · cases b
    exacts [h1, h2]
  · obtain ⟨b, hb⟩ := ends_ref e L
    exact ⟨b, (hb _ _ η i _).2⟩

theorem h_lim (e : Bdry) (α : ℝ) (l : ℕ) : ∀ᵐ p : ℝ × ℝ,
    (∀ L, (e.toEnds L).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (wL p) ≠ 0) ∧
      Tendsto (fun L => Seg.lg ((e.r * L : ℕ) : ℝ) ((e.toEnds L).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (wL p)))
        atTop (𝓝 (Th p.1 (p.2 - π + 2 * l * (π*α)))) := by
  have h := fun b => Edge.lim ((e.ref b).toEnds 0) α l
  simp only [Bdry.toEnds_r, Bdry.ref_r] at h
  filter_upwards [h false, h true] with p h1 h2
  refine lg_two (a := fun b L => ((e.ref b).toEnds 0).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (wL p))
    (fun b => ?_) fun L => ?_
  · cases b
    exacts [h1, h2]
  · obtain ⟨b, hb⟩ := ends_ref e L
    refine ⟨b, ?_⟩
    rw [Ends.h_eq, Ends.h_eq, norm_mul, norm_mul, (hb _ _ _ l _).1, Bdry.toEnds_r, Bdry.toEnds_r, Bdry.ref_r]

/-! ### The limits of the root measures, Δ ≥ 1 -/

section Axis
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {b z ν : ℝ} (hz : z ≤ 0)
include hz

/-- `Lim.thmA_isotropic` for boundary terms that depend on the length. -/
theorem thmA_isotropic_ends {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes (l z b) (T z b)) I) (e : Bdry)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused ((e.toEnds L).h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (e.r * L) (r L ω)) -
      ∫ p, f p ∂(Axis.target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0) := by
  have F := _root_.XXZ.AnnalsGibbs.TBA.field_isotropic hl hT
  have hν' : densityTBA volume (holes (l z b) (T z b)) (T z b) = ν := by
    have := (F.deriv_z z hz b).unique hd
    linarith
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have C : TBA.Competitor volume lineModel.S.s (holes (l z b) (T z b)) (T z b) :=
    equilibrium_competitor lineModel (by rw [hs]; exact hl z b) (by rw [hs]; exact hT z b)
  refine ⟨?_, fun f ε hε => ?_⟩
  · rw [← hν', (densityTBA_eq C).1]; exact (Densities.of_competitor C).summ.hasSum
  · refine roots_isotropic (hl z b) (hT z b) hI P e.tendsto_rL r hr (by rw [hν']; exact hν)
      (c := fun L => (e.toEnds L).c₀ id (fun _ => 1) Complex.I)
      (fun k => c₀_lim e differentiable_id (differentiable_const _) rfl one_ne_zero ⟨1, one_ne_zero⟩ k) ?_ f hε
    have e1 : ∀ L, (e.toEnds L).h id (fun _ => 1) Complex.I L = fun (l : ℕ) w =>
        (e.toEnds L).c₀ id (fun _ => 1) Complex.I l w * ((w + 2 * l * Complex.I) / 2) ^ (e.r * L) := by
      intro L
      funext l w
      rw [Ends.h_eq, e.toEnds_r]
      congr 2
      change w/2 + l * Complex.I = _
      ring
    simp only [e1] at h315
    exact h315

/-- `Lim.thmA_easyAxis` for boundary terms that depend on the length. -/
theorem thmA_easyAxis_ends {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I) (e : Bdry)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused ((e.toEnds L).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ r L ω)) - ∫ q, f (zeta q) ∂(Axis.target volume (Real.arcosh Δ)
        (fun j x => T z b j x - holes (l z b) (T z b) j x) (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0) := by
  have F := _root_.XXZ.AnnalsGibbs.TBA.field_easyAxis hΔ hl hT
  have hν' : densityTBA volume (holes (l z b) (T z b)) (T z b) = ν := by
    have := (F.deriv_z z hz b).unique hd
    linarith
  have C : TBA.Competitor volume (circleModel Δ hΔ).S.s (holes (l z b) (T z b)) (T z b) :=
    equilibrium_competitor (circleModel Δ hΔ) (hl z b) (hT z b)
  refine ⟨?_, fun f ε hε => ?_⟩
  · rw [← hν', (densityTBA_eq C).1]; exact (Densities.of_competitor C).summ.hasSum
  · have hc0 : Complex.cos 0 ≠ 0 := by rw [Complex.cos_zero]; exact one_ne_zero
    have hs1 : ∃ v, Complex.sin v ≠ 0 := ⟨((π/2 : ℝ) : ℂ), by rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp⟩
    refine roots_easyAxis hΔ (hl z b) (hT z b) hI P e.tendsto_rL r hr (by rw [hν']; exact hν)
      (c := fun L => (e.toEnds L).c₀ Complex.sin Complex.cos (Real.arcosh Δ * Complex.I))
      (fun k => c₀_lim e Complex.differentiable_sin Complex.differentiable_cos Complex.sin_zero hc0 hs1 k) ?_ f hε
    have e1 : ∀ L, (e.toEnds L).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L = fun (l : ℕ) w =>
        (e.toEnds L).c₀ Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) l w *
          Complex.sin ((w + 2 * l * Real.arcosh Δ * Complex.I) / 2) ^ (e.r * L) := by
      intro L
      funext l w
      rw [Ends.h_eq, e.toEnds_r]
      congr 3
      ring
    simp only [e1] at h315
    exact h315

end Axis

/-! ### The limits of the root measures, 0 < Δ < 1 -/

section Roots
variable {α : ℝ} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- `Ang.roots_irrational` for boundary terms that depend on the length. -/
theorem roots_irrational_ends (hL : IsLen α ⊤) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j, 1 ≤ j → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Bdry)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - nuE ⊤ α b z|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused ((e.toEnds L).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0) := by
  have hreg := eq_reg hL b z
  have hpos := eq_pos hL b z
  have C := eqComp hL b z
  refine prob_plane (α := α) (H := hE ⊤ α b z) P hL
    (fun j h1 h2 x y hy => prim_unique (eq_prim hL b z (fun j h1 _ => hI j h1) (fun j h1 _ => hI0 j h1) fun j h1 _ => hId j h1)
      (eq_prim_J hL b z) h1 h2 x hy)
    (N := fun L => ((e.r * L : ℕ) : ℝ)) (tendsto_natCast_atTop_atTop.comp e.tendsto_rL)
    (e := fun L => (e.toEnds L).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
    (k := fun L => Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (e.toEnds L))
    (fun L => Edge.edgeP (e.toEnds L) (π*α) L) (fun l => h_lim e α l) (fun i => fac_lim e _ i)
    (Q := fun L ω => Qplane (r L ω)) (Vr := fun L ω x u => VC (rootM (e.r * L) (cylP ∘ r L ω)) ((u : ℝ) : Circ) x)
    (κr := fun L ω => κplane (e.r * L) (r L ω)) (fun L ω => (ae_not_rootP (r L ω)).mono fun p hp =>
      Qplane_lg_wL (e.r * L) (r L ω) hp)
    (fun L ω => Qplane_per (r L ω)) h315 (mass := fun L ω => (n L ω : ℝ) / (e.r * L : ℕ)) hν (ι := Empty)
    (aux := fun i _ _ => i.elim) (fun i => i.elim) (fun i => i.elim) (fun φ ω hφ hm _ => ?_)
  let m : ℕ → Measure Cyl := fun k => rootM (e.r * φ k) (cylP ∘ r (φ k) (ω k))
  haveI hfin : ∀ k, IsFiniteMeasure (m k) := fun k => inferInstance
  have h1 : ∀ k, (m k).map reflCyl = m k := fun k => by
    obtain ⟨σ, hσ⟩ := hr (φ k) (ω k)
    exact rootM_refl _ _ hσ
  have h2 : Tendsto (fun k => (m k).real univ) atTop (𝓝 (nuE ⊤ α b z)) := hm.congr fun k => (rootM_univ _ _).symm
  obtain ⟨ψ, m₀, hm₀, hψ, h3, h4, h5, h6⟩ := comp_plane h1 h2
  refine ⟨ψ, fun x u => VC m₀ ((u : ℝ) : Circ) x, hψ, ae_cover h6, fun h7 => ?_⟩
  have hD : ∀ r, 1 ≤ r → DRow α (hE ⊤ α b z) m₀ r := fun r h1 =>
    DRow_of_ED hL hreg h1 le_top (ED_zero hL C hreg (fun r h1 => ae_of_all _ fun x => (hpos r h1 le_top x).1)
      (fun r h1 => ae_of_all _ fun x => (hpos r h1 le_top x).2) (V := fun x s => VP m₀ s x)
      (h7.mono fun p hp => ⟨_, _, _, _, hp⟩) (fun x s j => VP_per m₀ j rfl x) (VC_meas₂ m₀) r h1)
  have h8 := strings_of_rows hL C hD h4 h5.le
  have h9 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h3) (BoundedContinuousFunction.mkOfCompact f)
  have h10 : ∀ (ρ : Measure Cyl) [IsFiniteMeasure ρ], ∫ p, f p ∂(ρ.map zeta) = ∫ q, f (zeta q) ∂ρ := fun ρ _ =>
    integral_map zeta_meas.aemeasurable f.continuous.aestronglyMeasurable
  have h11 : Tendsto (fun k => ∫ p, f p ∂((m (ψ k)).map zeta)) atTop (𝓝 (∫ p, f p ∂(m₀.map zeta))) := h9
  rw [h10 m₀] at h11
  have h12 : Tendsto (fun k => ∫ q, f (zeta q) ∂(m (ψ k))) atTop (𝓝 (∫ q, f (zeta q) ∂m₀)) := h11.congr fun k => h10 _
  rw [h8] at h12
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 h12) ε hε
  refine ⟨k, fun h13 => ?_⟩
  have h14 := hk k le_rfl
  rw [Real.dist_eq] at h14
  exact absurd h13 (not_le.2 h14)

/-- `Ang.roots_rational` for boundary terms that depend on the length. -/
theorem roots_rational_ends {J : ℕ} (hJ : Complete α J) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0)
    (e : Bdry) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - nuE J α b z|}) atTop (𝓝 0))
    (h315 : LimitABp J α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused ((e.toEnds L).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (h523 : LimitDp α (π * (row α J).c) (calP ((row α J).u + (row α J).v : ℕ) (I J) fun x =>
      TE α b z J x - rhoE J α b z J x - tauE J α b z x) P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0) := by
  have hL := hJ.isLen
  have hJ1 := hJ.one_le
  have hreg := eq_reg hL b z
  have hpos := eq_pos hL b z
  have C := eqComp hL b z
  have hprim := eq_prim hL b z hI hI0 hId
  have hc := mul_pos Real.pi_pos (hL.c_pos hJ1 le_rfl)
  set Pc := calP ((row α J).u + (row α J).v : ℕ) (I J) fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x with hPc
  refine prob_plane (α := α) (H := hE J α b z) P hL
    (fun j h1 h2 x y hy => prim_unique hprim (eq_prim_J hL b z) h1 h2 x hy)
    (N := fun L => ((e.r * L : ℕ) : ℝ)) (tendsto_natCast_atTop_atTop.comp e.tendsto_rL)
    (e := fun L => (e.toEnds L).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
    (k := fun L => Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (e.toEnds L))
    (fun L => Edge.edgeP (e.toEnds L) (π*α) L) (fun l => h_lim e α l) (fun i => fac_lim e _ i)
    (Q := fun L ω => Qplane (r L ω)) (Vr := fun L ω x u => VC (rootM (e.r * L) (cylP ∘ r L ω)) ((u : ℝ) : Circ) x)
    (κr := fun L ω => κplane (e.r * L) (r L ω)) (fun L ω => (ae_not_rootP (r L ω)).mono fun p hp =>
      Qplane_lg_wL (e.r * L) (r L ω) hp)
    (fun L ω => Qplane_per (r L ω)) h315 (mass := fun L ω => (n L ω : ℝ) / (e.r * L : ℕ)) hν (ι := ℕ)
    (aux := fun n L ω => volume (FailD α Pc ((e.r * L : ℕ) : ℝ) (Qplane (r L ω)) (Kpun (π * (row α J).c) n) (1/((n:ℝ)+1))))
    (fun n => h523 _ (Kpun_compact _ _) (fun p hp =>
      ⟨Kbox_lt hc hp.1, abs_pos.1 (lt_of_lt_of_le (by positivity) hp.2)⟩) _ (by positivity))
    (fun n L ω => ne_top_of_le_ne_top (Kpun_compact _ n).measure_lt_top.ne (measure_mono fun p hp => hp.1))
    (fun φ ω hφ hm haux => ?_)
  let m : ℕ → Measure Cyl := fun k => rootM (e.r * φ k) (cylP ∘ r (φ k) (ω k))
  haveI hfin : ∀ k, IsFiniteMeasure (m k) := fun k => inferInstance
  have h1 : ∀ k, (m k).map reflCyl = m k := fun k => by
    obtain ⟨σ, hσ⟩ := hr (φ k) (ω k)
    exact rootM_refl _ _ hσ
  have h2 : Tendsto (fun k => (m k).real univ) atTop (𝓝 (nuE J α b z)) := hm.congr fun k => (rootM_univ _ _).symm
  obtain ⟨ψ, m₀, hm₀, hψ, h3, h4, h5, h6⟩ := comp_plane h1 h2
  refine ⟨ψ, fun x u => VC m₀ ((u : ℝ) : Circ) x, hψ, ae_cover h6, fun h7 => ?_⟩
  -- (5.3) for the limit
  have hT : ∀ r : ℕ, 1 ≤ r → r ≤ J → ∀ᵐ x, 0 < TE α b z r x := fun r a1 a2 =>
    ae_of_all _ fun x => (hpos r a1 (by exact_mod_cast a2) x).1
  have hρ : ∀ r : ℕ, 1 ≤ r → r < J → ∀ᵐ x, 0 < rhoE J α b z r x := fun r a1 a2 =>
    ae_of_all _ fun x => (hpos r a1 (by exact_mod_cast a2.le) x).2
  have hper : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ) (ς : ℕ → ℂ),
      PtL α (Plane.holes (J:ℕ∞) (TE α b z) (rhoE J α b z) (tauE J α b z)) J
      (fun s => VP m₀ s p.1) p.1 p.2 N κ e q ∧ ∀ L, ‖ς L‖ = 1 ∧ q L ((row α J).u + (row α J).v) = ς L * q L 0 ∧
        q L ((row α J).u + (row α J).v + 1) = ς L * q L 1 := by
    choose ς h9 h10 using fun k => Q_period hJ (r (φ (ψ k)) (ω (ψ k)))
    filter_upwards [h7] with p hp
    exact ⟨_, _, _, _, ς, hp, fun k => ⟨h9 k, h10 k _ 0, h10 k _ 1⟩⟩
  have hD : ∀ r : ℕ, 1 ≤ r → r ≤ J → DRow α (Plane.holes (J:ℕ∞) (TE α b z) (rhoE J α b z) (tauE J α b z)) m₀ r :=
    fun r a1 a2 => DRow_of_ED hL hreg a1 (by exact_mod_cast a2) (E_zero_rational hJ C hreg hT hρ (V := fun x s => VP m₀ s x)
      (fun x s j => VP_per m₀ j rfl x) hper (J - r) r a1 (by omega)).1
  -- (5.27) for the limit
  have hE : EdgeV α J (TE α b z) (rhoE J α b z) (tauE J α b z) m₀ := by
    have h8 := dlog_ae (α := α) (t := π * (row α J).c) hc (Pc := Pc) (N := fun k => ((e.r * φ k : ℕ) : ℝ))
      (Q := fun k => Qplane (r (φ k) (ω k))) haux
    exact edge_of_KV hJ C (fun x y hy => hprim.deriv J hJ1 le_rfl x y hy) (KV_shift (N := fun k => e.r * φ (ψ k))
      (fun k => r (φ (ψ k)) (ω (ψ k))) h3 (h8.mono fun p hp hy hx => (hp hy hx).comp hψ.tendsto_atTop))
  have h8 := strings_rational hJ C hreg hD hE h4 h5.le
  have h9 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h3) (BoundedContinuousFunction.mkOfCompact f)
  have h10 : ∀ (ρ : Measure Cyl) [IsFiniteMeasure ρ], ∫ p, f p ∂(ρ.map zeta) = ∫ q, f (zeta q) ∂ρ := fun ρ _ =>
    integral_map zeta_meas.aemeasurable f.continuous.aestronglyMeasurable
  have h11 : Tendsto (fun k => ∫ p, f p ∂((m (ψ k)).map zeta)) atTop (𝓝 (∫ p, f p ∂(m₀.map zeta))) := h9
  rw [h10 m₀] at h11
  have h12 : Tendsto (fun k => ∫ q, f (zeta q) ∂(m (ψ k))) atTop (𝓝 (∫ q, f (zeta q) ∂m₀)) := h11.congr fun k => h10 _
  rw [h8] at h12
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 h12) ε hε
  refine ⟨k, fun h13 => ?_⟩
  have h14 := hk k le_rfl
  rw [Real.dist_eq] at h14
  exact absurd h13 (not_le.2 h14)

end Roots

#print axioms thmA_isotropic_ends
#print axioms thmA_easyAxis_ends
#print axioms roots_irrational_ends
#print axioms roots_rational_ends
end XXZ.AnnalsGibbs.TBA.Main
end
