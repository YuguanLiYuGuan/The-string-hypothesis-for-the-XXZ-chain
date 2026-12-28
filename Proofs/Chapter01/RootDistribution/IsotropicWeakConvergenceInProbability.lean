import Original56.AxisChain
import Original56.PlaneChain
import AnnalsGibbs.ClaudeTBAGapC27

/-!
(1.6) in a fixed sector as convergence in probability, from the line measures obtained by the Laplacian
(09_segments.tex:42-45, 10_axisroots.tex:169-175, 13_matching.tex:102-107).

The modules `AxisChain` and `PlaneChain` identify every weak limit of the root measures along almost every sequence of samples
with the string measure.  Here the subsequence argument of the text gives the convergence of the whole sequence.

* `prob_of_limits`: random points x_L of a space in which every sequence of values has a convergent subsequence converge in
  probability if, for almost every sequence of samples, σ is the only limit of subsequences.
* `prob_isotropic`, `prob_easyAxis`, `prob_irrational`, `prob_rational`: for every continuous function F on the plane with the
  point infinity (Δ = 1), on the cylinder with its two ends (Δ > 1 and Δ = cos πα, 0 < α ≤ 1/2), ∫F dμ_L → ∫F dσ in probability,
  with the string measure σ of (1.6).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Bridge Bridge.Steps
open Axis (Cyl VC mC)
open scoped LogQuad

/-! ### The subsequence argument -/

section Subsequence
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- **The subsequence argument** (09_segments.tex:42-45): if every sequence of samples has a subsequence along which x_L
converges, and σ is the only limit along subsequences for almost every sequence of samples, then F(x_L) → F(σ) in probability. -/
theorem prob_of_limits {E : Type*} [TopologicalSpace E] {x : ∀ L, Ω L → E} {σ : E}
    (h1 : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ω : ∀ k, Ω (φ k), ∃ (θ : ℕ → ℕ) (μ : E), StrictMono θ ∧
      Tendsto (fun k => x (φ (θ k)) (ω (θ k))) atTop (𝓝 μ))
    (h2 : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => P (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : E), StrictMono χ → Tendsto (fun k => x (φ (ψ (χ k))) (ω (χ k))) atTop (𝓝 μ) → μ = σ)
    {F : E → ℝ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |F (x L ω) - F σ|}) atTop (𝓝 0) :=
  Lim.prob_of_product P (fun _ => MeasurableSet.of_discrete) fun φ hφ => by
    obtain ⟨ψ, hψ, h3⟩ := h2 φ hφ
    refine ⟨ψ, hψ, h3.mono fun ω h4 => ?_⟩
    have h5 : Tendsto (fun k => x (φ (ψ k)) (ω k)) atTop (𝓝 σ) :=
      tendsto_of_limits (fun χ hχ => h1 _ (hφ.comp (hψ.comp hχ)) fun k => ω (χ k)) h4
    have h6 := ((hF.tendsto σ).comp h5).eventually (Metric.ball_mem_nhds _ hε)
    exact h6.mono fun k hk h7 => absurd (show |F (x (φ (ψ k)) (ω k)) - F σ| < ε by rwa [← Real.dist_eq]) (not_lt.2 h7)

/-- The integral of a continuous function depends continuously on the finite measure. -/
theorem integral_cont (F : C(OnePoint ℂ, ℝ)) :
    Continuous fun μ : FiniteMeasure (OnePoint ℂ) => ∫ w, F w ∂(μ : Measure (OnePoint ℂ)) :=
  continuous_iff_continuousAt.2 fun _ =>
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id (BoundedContinuousFunction.mkOfCompact F)

theorem integral_sph (F : C(OnePoint ℂ, ℝ)) (μ : Measure Cyl) [IsFiniteMeasure μ] :
    ∫ w, F w ∂(sph μ : Measure (OnePoint ℂ)) = ∫ c, F (zeta c) ∂μ :=
  integral_map zeta_meas.aemeasurable F.continuous.aestronglyMeasurable

/-- The same for measures on the cylinder with its two ends. -/
theorem prob_of_cyl {M : ∀ L, Ω L → Measure Cyl} [∀ L ω, IsFiniteMeasure (M L ω)] {σ : Measure Cyl} [IsFiniteMeasure σ]
    (h1 : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ω : ∀ k, Ω (φ k), ∃ (θ : ℕ → ℕ) (μ : Measure Cyl) (_ : IsFiniteMeasure μ),
      StrictMono θ ∧ Tendsto (fun k => sph (M (φ (θ k)) (ω (θ k)))) atTop (𝓝 (sph μ)))
    (h2 : WeakLimits P M fun μ => μ = σ) (F : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |∫ c, F (zeta c) ∂(M L ω) - ∫ c, F (zeta c) ∂σ|}) atTop (𝓝 0) := by
  have key := prob_of_limits P (x := fun L ω => sph (M L ω)) (σ := sph σ)
    (fun φ hφ ω => by obtain ⟨θ, μ, hμ, hθ, h⟩ := h1 φ hφ ω; exact ⟨θ, sph μ, hθ, h⟩)
    (fun φ hφ => by
      obtain ⟨ψ, hψ, h3⟩ := h2 φ hφ
      refine ⟨ψ, hψ, h3.mono fun ω h4 χ μ' hχ hμ' => ?_⟩
      obtain ⟨θ, μ, hμ, hθ, h⟩ := h1 _ (hφ.comp (hψ.comp hχ)) fun k => ω (χ k)
      obtain rfl := tendsto_nhds_unique (hμ'.comp hθ.tendsto_atTop) h
      have h5 := h4 (χ ∘ θ) μ (hχ.comp hθ) h
      simp only [h5]) (integral_cont F) hε
  simpa only [integral_sph] using key
end Subsequence

/-! ### Δ ≥ 1 -/

section Axis
open Axis (lineHeights circHeights VL)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}

/-- **(1.6) in a fixed sector, Δ = 1, by the derivation of the text**: μ_L → Σ_j Σ_{k=1}^j (x ↦ x + i(2k-j-1))_*(ρ_j dx) weakly in
probability, on the plane with the point infinity. -/
theorem prob_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ} [∀ L, Nonempty (Sector L (m L))]
    (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
    (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b 1) (ν-1/2) z) (F : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => gibbsD 1 per a g V b L {i | ε ≤ |∫ w, F w ∂(rootM ((ends per a g).r * L) (r L i)) -
      ∫ w, F w ∂(Axis.target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' := hl z b; have hT' := hT z b
  rw [← hs] at hl' hT'
  have hpt : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  have hfin := Lim.target_finite (Axis.equilibrium_competitor lineModel hl' hT') 1
    (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hpt
  exact prob_of_limits (gibbsD 1 per a g V b) (x := fun L i => rootF ((ends per a g).r * L) (r L i)) (σ := ⟨_, hfin⟩)
    (fun φ hφ ω => by obtain ⟨θ, μ, hθ, h, -⟩ := exists_weak_isotropic hF hr hn hφ ω; exact ⟨θ, μ, hθ, h⟩)
    (fun φ hφ => by
      obtain ⟨ψ, hψ, h3⟩ := Chain.law_isotropic hl hT hF hr hm hν hν' hn hz hφ
      exact ⟨ψ, hψ, h3.mono fun ω h4 χ μ hχ hμ => Subtype.ext (h4 χ μ hχ hμ).1⟩) (integral_cont F) hε

/-- **(1.6) in a fixed sector, Δ > 1, by the derivation of the text**, t = arcosh Δ:
μ_L → Σ_j Σ_{k=1}^j (x ↦ x + i(2k-j-1)t)_*(ρ_j dx) weakly in probability, on the cylinder with its two ends. -/
theorem prob_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool} [∀ L, Nonempty (Sector L (m L))]
    (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
    (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z) (F : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => gibbsD Δ per a g V b L {i | ε ≤ |∫ c, F (zeta c) ∂(rootM ((ends per a g).r * L) (cyl ∘ r L i)) -
      ∫ c, F (zeta c) ∂(Axis.target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0) := by
  have hfin := Lim.target_finite (Axis.equilibrium_competitor (circleModel Δ hΔ) (hl z b) (hT z b)) (Real.arcosh Δ)
    (pt := fun x v => (Sum.inl (x, v) : Cyl)) measurable_inl
  exact prob_of_cyl (gibbsD Δ per a g V b) (M := fun L i => rootM ((ends per a g).r * L) (cyl ∘ r L i))
    (fun φ hφ ω => by obtain ⟨θ, μ, hμ, hθ, h, -⟩ := exists_weak_easyAxis hF hr hn hφ ω; exact ⟨θ, μ, hμ, hθ, h⟩)
    (fun φ hφ => by
      obtain ⟨ψ, hψ, h3⟩ := Chain.law_easyAxis hΔ hl hT hF hr hm hν hν' hn hz hφ
      exact ⟨ψ, hψ, h3.mono fun ω h4 χ μ _ hχ hμ => (h4 χ μ hχ hμ).1⟩) F hε
end Axis

/-! ### Δ = cos πα -/

section Plane
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)
variable {n : ℕ → ℕ} {V : ∀ L, Frame L (n L)} {f : Inversion.Reorder.Fusion.Ends.Values n} {q : ∀ L, Coeff L (n L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (n L))]
  {r : ∀ L (_ : Sector L (n L)), Fin ((ends per a g).r * n L) → ℂ ⊕ Bool}

/-- **(1.6) in a fixed sector at an irrational angle, by the derivation of the text**: μ_L → Σ_j Σ_k (x ↦ x + iθ_{j,k})_*(ρ_j dx)
weakly in probability, on the cylinder with its two ends. -/
theorem prob_irrational (hF : ∀ L, Fixed per L (n L) (π*α) a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
    (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (hm : ∀ L, n L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hn : Tendsto (fun L => (n L:ℝ)/L) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
    (F : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => gibbs per (π*α) a g V b L {i | ε ≤ |∫ c, F (zeta c) ∂(rootM ((ends per a g).r * L) (cylP ∘ r L i)) -
      ∫ c, F (zeta c) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
      atTop (𝓝 0) := by
  have hL := inf_of_irrational h0 h1 hi
  have : IsFiniteMeasure ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) :=
    cylT_fin hL (eqComp hL b z)
  exact prob_of_cyl (gibbs per (π*α) a g V b) (M := fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i))
    (fun φ hφ ω => by obtain ⟨θ, μ, hμ, hθ, h, -⟩ := exists_weak hF hr hn hφ ω; exact ⟨θ, μ, hμ, hθ, h⟩)
    (fun φ hφ => by
      obtain ⟨ψ, hψ, h3⟩ := strings_lap_irrational hF hr h0 h1 hm hν hn hz hν' hi φ hφ
      exact ⟨ψ, hψ, h3.mono fun ω h4 χ μ _ hχ hμ => (h4 χ μ hχ hμ).2⟩) F hε

/-- **(1.6) in a fixed sector at a rational angle α = p/s, by the derivation of the text**, for the bases and Baxter polynomials
prescribed there: the strings are those of the J rows and of the second terminal type. -/
theorem prob_rational {p s J : ℕ} (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
    (hF : ∀ L, Prescribed per L (n L) p s (π*α) a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
    (hm : ∀ L, n L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun L => (n L:ℝ)/L) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) (F : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => gibbs per (π*α) a g V b L {i | ε ≤ |∫ c, F (zeta c) ∂(rootM ((ends per a g).r * L) (cylP ∘ r L i)) -
      ∫ c, F (zeta c) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
      atTop (𝓝 0) := by
  have hL := hJ.isLen
  have : IsFiniteMeasure ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) :=
    cylT_fin hL (eqComp hL b z)
  exact prob_of_cyl (gibbs per (π*α) a g V b) (M := fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i))
    (fun φ hφ ω => by
      obtain ⟨θ, μ, hμ, hθ, h, -⟩ := exists_weak (fun L => (hF L).fixed (Lines.sinh_ne h0 (h1.trans_lt (by norm_num)))) hr hn hφ ω
      exact ⟨θ, μ, hμ, hθ, h⟩)
    (fun φ hφ => by
      obtain ⟨ψ, hψ, h3⟩ := strings_lap_rational hps hα h0 h1 hJ hF hr hm hν hν' hn hz φ hφ
      exact ⟨ψ, hψ, h3.mono fun ω h4 χ μ _ hχ hμ => (h4 χ μ hχ hμ).2⟩) F hε
end Plane

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.prob_isotropic
#print axioms XXZ.AnnalsGibbs.TBA.Original.prob_easyAxis
#print axioms XXZ.AnnalsGibbs.TBA.Original.prob_irrational
#print axioms XXZ.AnnalsGibbs.TBA.Original.prob_rational
