import Original56.AxisLaw
import Original56.AxisDiff
import Bridge.StepsAxisLine

/-!
10_axisroots.tex:143-175 for the finite chains, Δ = 1 and Δ > 1, by the derivation of the text.

The chains, the laws and the weak limits are those of `StepsAxisSeg.lean`: the samples of the length L are the joint eigenvectors
of the sector N = m_L with the Gibbs law e^{-bE}, m_L/L → ν, 0 < ν ≤ 1/2 and p_z(b,z) = ν - 1/2; the chains are periodic with a
twist or open with two end fields.  Every subsequence φ of the lengths has a further one φ∘ψ such that for almost every sequence
of samples the statements hold for every weak limit μ of the root measures (1.3).

* `line_isotropic`, `line_easyAxis`: μ_{j-1} = μ_{j+1} + ρ_j dx for every j ≥ 1, and the lines at the heights (j-1)t+y and
  (j+1)t+y have the same measure for 0 < |y| < t.  This follows from the two formulas of lines 146-152 with the Laplacian and the
  jump of the normal derivative, before (1.6) is known.
* `law_isotropic`, `law_easyAxis`: (1.6), μ_k = Σ ρ_j dx over j = |k|+1, |k|+3, …, and no mass elsewhere.

The inputs from the chain are (5.3) (`diff_isotropic`, `diff_easyAxis`), the conjugation symmetry and the mass ν of the weak
limits, and Σ_j j∫ρ_j = ν (`rho_sum_*`, Proposition 4.3 and p = P).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original.Chain
open Lim Seg Plane Ang Inv Har Bridge Bridge.Steps
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC lineX mL mC)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open scoped LogQuad

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ} [∀ L, Nonempty (Sector L (m L))]
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
  {φ : ℕ → ℕ} (hφ : StrictMono φ)
include hl hT hF hr hm hν hν' hn hz hφ

/-- **The line measures at Δ = 1 from the distributional Laplacian** (10_axisroots.tex:153-161): μ_{j-1} = μ_{j+1} + ρ_j dx for
all j ≥ 1, and the lines at the heights j-1+y and j+1+y, 0 < |y| < 1, have the same measure. -/
theorem line_isotropic :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) → ∀ j : ℕ, 1 ≤ j →
        lineX (mL μ) ((j:ℝ) - 1) = lineX (mL μ) ((j:ℝ) + 1) +
          (volume.withDensity fun x => ENNReal.ofReal (T z b j x - holes (l z b) (T z b) j x)) ∧
        ∀ y : ℝ, |y| < 1 → y ≠ 0 → lineX (mL μ) ((j:ℝ) - 1 + y) = lineX (mL μ) ((j:ℝ) + 1 + y) := by
  obtain ⟨I, hI⟩ := data_isotropic hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := diff_isotropic hl hT hI hF hr hn hφ hm hν hz hν'
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ j hj => ?_⟩
  have h3 := line_of_strip (hr := one_pos) (strip_isotropic (hl z b) (hT z b) hI (h2 χ μ hχ hμ).2.2 hj)
  rw [mul_one, mul_one] at h3
  exact h3

/-- **(1.6) at Δ = 1 by the derivation of the text** (10_axisroots.tex:143-175): every weak limit of the root measures is
Σ_j Σ_{k=1}^j (x ↦ x + i(2k-j-1))_*(ρ_j dx); on the line at the integer height k it is Σ ρ_j dx over j = |k|+1, |k|+3, …. -/
theorem law_isotropic :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        (μ : Measure (OnePoint ℂ)) = Axis.target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) ∧
        (∀ k : ℤ, lineX (mL μ) k = Measure.sum fun i : ℕ => volume.withDensity fun x =>
          ENNReal.ofReal (T z b (k.natAbs + 1 + 2*i) x - holes (l z b) (T z b) (k.natAbs + 1 + 2*i) x)) ∧
        mL μ {p | ∀ k : ℤ, p.2 ≠ k} = 0 ∧ (μ : Measure (OnePoint ℂ)) {OnePoint.infty} = 0 := by
  obtain ⟨I, hI⟩ := data_isotropic hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := diff_isotropic hl hT hI hF hr hn hφ hm hν hz hν'
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h2 χ μ hχ hμ
  have c4 := c2.trans (rho_sum_isotropic hl hT hν hν' hz).symm
  obtain ⟨h3, h4, h5⟩ := Original.law_isotropic (hl z b) (hT z b) hI c1 c4 c3
  refine ⟨h5, fun k => ?_, ?_, h4⟩
  · have h6 := Axis.lineX_strM (μ := (volume : Measure ℝ)) (ρ := fun j x => T z b j x - holes (l z b) (T z b) j x) one_ne_zero k
    rw [mul_one] at h6
    rw [h3]; exact h6
  · have h6 := Axis.strM_off (μ := (volume : Measure ℝ)) (t := 1) (ρ := fun j x => T z b j x - holes (l z b) (T z b) j x)
    simp only [mul_one] at h6
    rw [h3]; exact h6

end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool} [∀ L, Nonempty (Sector L (m L))]
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
  {φ : ℕ → ℕ} (hφ : StrictMono φ)
include hΔ hl hT hF hr hm hν hν' hn hz hφ

/-- **The line measures for Δ > 1 from the distributional Laplacian** (10_axisroots.tex:153-161), t = arcosh Δ:
μ_{j-1} = μ_{j+1} + ρ_j dx for all j ≥ 1, μ_k at the height kt, and the lines at the heights (j-1)t+y and (j+1)t+y, 0 < |y| < t,
have the same measure. -/
theorem line_easyAxis :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ j : ℕ, 1 ≤ j →
        lineX (mC μ) (((j:ℝ) - 1) * Real.arcosh Δ) = lineX (mC μ) (((j:ℝ) + 1) * Real.arcosh Δ) +
          (volume.withDensity fun x => ENNReal.ofReal (T z b j x - holes (l z b) (T z b) j x)) ∧
        ∀ y : ℝ, |y| < Real.arcosh Δ → y ≠ 0 →
          lineX (mC μ) (((j:ℝ) - 1) * Real.arcosh Δ + y) = lineX (mC μ) (((j:ℝ) + 1) * Real.arcosh Δ + y) := by
  obtain ⟨I, hI⟩ := data_easyAxis hΔ hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := diff_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz hν'
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ j hj => ?_⟩
  exact line_of_strip (hr := Real.arcosh_pos hΔ) (strip_easyAxis hΔ (hl z b) (hT z b) hI (h2 χ μ hχ hμ).2.2 hj)

/-- **(1.6) for Δ > 1 by the derivation of the text** (10_axisroots.tex:143-175), t = arcosh Δ: every weak limit of the root
measures is Σ_j Σ_{k=1}^j (x ↦ x + i(2k-j-1)t)_*(ρ_j dx); on the line at the height kt it is Σ ρ_j dx over j = |k|+1, |k|+3, …. -/
theorem law_easyAxis :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        μ = Axis.target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (Sum.inl (x, v) : Cyl)) ∧
        (∀ k : ℤ, lineX (mC μ) (k * Real.arcosh Δ) = Measure.sum fun i : ℕ => volume.withDensity fun x =>
          ENNReal.ofReal (T z b (k.natAbs + 1 + 2*i) x - holes (l z b) (T z b) (k.natAbs + 1 + 2*i) x)) ∧
        mC μ {p | ∀ k : ℤ, p.2 ≠ k * Real.arcosh Δ} = 0 ∧ ∀ e : Bool, μ {Sum.inr e} = 0 := by
  obtain ⟨I, hI⟩ := data_easyAxis hΔ hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := diff_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz hν'
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h2 χ μ hχ hμ
  have c4 := c2.trans (rho_sum_easyAxis hΔ hl hT hν hν' hz).symm
  obtain ⟨h3, h4, h5⟩ := Original.law_easyAxis hΔ (hl z b) (hT z b) hI c1 c4 c3
  refine ⟨h5, fun k => ?_, ?_, h4⟩
  · rw [h3]
    exact Axis.lineX_strM (Real.arcosh_pos hΔ).ne' k
  · rw [h3]
    exact Axis.strM_off

end EasyAxis

#print axioms line_isotropic
#print axioms law_isotropic
#print axioms line_easyAxis
#print axioms law_easyAxis

end XXZ.AnnalsGibbs.TBA.Original.Chain
