import Original56.AxisChain
import Bridge.StepsAxisJump

/-!
The first equality of (5.13) for Δ ≥ 1 with the two normal derivatives (10_axisroots.tex:143-161).

t = 1 for Δ = 1 and t = arcosh Δ for Δ > 1; I_n are the functions (3.16), and `vertexD t I j` is the function of lines 146-152
that is equal to V((j-1)t+y) - V((j+1)t+y) for 0 < |y| < t.  P and M are the limits of its derivative in y at y = 0⁺ and y =
0⁻, which exist at every x, and (P - M)/2π = ½(2CX_{j+1} - X_j - X_{j+2}) = ρ_j.

* `normal_lap_line`, `normal_lap_circ`: μ_{j-1} = μ_{j+1} + (P - M)/2π dx for every finite measure μ whose potential V satisfies
  the two formulas, Δ = 1 and Δ > 1.
* `normal_lap_isotropic`, `normal_lap_easyAxis`: the same for the weak limits of the root measures of the finite chains.

The equality of the measures comes from the distributional Laplacian (`strip_isotropic`, `strip_easyAxis`), not from (1.6).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Inv Har Bridge Bridge.Steps
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC lineX mL mC jumpX)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open scoped LogQuad

/-! ### One finite measure -/

section Line
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
  (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
  {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes l T)) I)
include hl hT hI

/-- **(5.13), first equality, Δ = 1** (10_axisroots.tex:153-161), for a finite measure whose potential satisfies the two formulas
of lines 146-152: μ_{j-1} = μ_{j+1} + (P - M)/2π dx, where P, M are the limits of the normal derivative at y = 0⁺ and y = 0⁻. -/
theorem normal_lap_line {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ]
    (hV : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
      (-1 < p.2 → p.2 < 0 → VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) = I j p.1 p.2 - I (j+1) p.1 (1 + p.2)) ∧
      (0 < p.2 → p.2 < 1 → VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) =
        -I (j+2) p.1 p.2 - I (j+1) p.1 (1 - p.2))) {j : ℕ} (hj : 1 ≤ j) :
    ∃ P M : ℝ → ℝ, (∀ x, Tendsto (deriv (vertexD 1 I j x)) (𝓝[>] 0) (𝓝 (P x)) ∧
        Tendsto (deriv (vertexD 1 I j x)) (𝓝[<] 0) (𝓝 (M x)) ∧ (P x - M x) / (2*π) = jumpX lineModel (holes l T) j x ∧
        jumpX lineModel (holes l T) j x = T j x - holes l T j x) ∧
      lineX (mL μ) ((j:ℝ) - 1) = lineX (mL μ) ((j:ℝ) + 1) +
        volume.withDensity fun x => ENNReal.ofReal ((P x - M x) / (2*π)) := by
  have hs' : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' := hl; have hT' := hT
  rw [← hs'] at hl' hT'
  obtain ⟨P, M, h5⟩ := normal_limits lineModel one_pos hl' hT' hI.one (line_side hl hT hI) hj
  refine ⟨P, M, fun x => ⟨(h5 x).2.1, (h5 x).2.2.1, (h5 x).2.2.2.2.1, (h5 x).2.2.2.2.1.symm.trans (h5 x).2.2.2.2.2⟩, ?_⟩
  have h3 := (line_of_strip one_pos (strip_isotropic hl hT hI hV hj)).1
  rw [mul_one, mul_one] at h3
  simp only [(h5 _).2.2.2.2.2]
  exact h3
end Line

section Circle
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
  (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
  (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
  {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes l T)) I)
include hl hT hI

/-- **(5.13), first equality, Δ > 1** (10_axisroots.tex:153-161), t = arcosh Δ, for a finite measure whose potential satisfies the
two formulas of lines 146-152: μ_{j-1} = μ_{j+1} + (P - M)/2π dx, where P, M are the limits of the normal derivative at y = 0⁺ and
y = 0⁻. -/
theorem normal_lap_circ {μ : Measure Cyl} [IsFiniteMeasure μ]
    (hV : ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
      (-Real.arcosh Δ < p.2 → p.2 < 0 →
        VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
          I j p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ + p.2)) ∧
      (0 < p.2 → p.2 < Real.arcosh Δ →
        VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
          -I (j+2) p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ - p.2))) {j : ℕ} (hj : 1 ≤ j) :
    ∃ P M : Circ → ℝ, (∀ x, Tendsto (deriv (vertexD (Real.arcosh Δ) I j x)) (𝓝[>] 0) (𝓝 (P x)) ∧
        Tendsto (deriv (vertexD (Real.arcosh Δ) I j x)) (𝓝[<] 0) (𝓝 (M x)) ∧
        (P x - M x) / (2*π) = jumpX (circleModel Δ hΔ) (holes l T) j x ∧
        jumpX (circleModel Δ hΔ) (holes l T) j x = T j x - holes l T j x) ∧
      lineX (mC μ) (((j:ℝ) - 1) * Real.arcosh Δ) = lineX (mC μ) (((j:ℝ) + 1) * Real.arcosh Δ) +
        volume.withDensity fun x => ENNReal.ofReal ((P x - M x) / (2*π)) := by
  have ht := Real.arcosh_pos hΔ
  obtain ⟨P, M, h5⟩ := normal_limits (circleModel Δ hΔ) ht hl hT hI.one (circle_side hΔ hl hT hI) hj
  refine ⟨P, M, fun x => ⟨(h5 x).2.1, (h5 x).2.2.1, (h5 x).2.2.2.2.1, (h5 x).2.2.2.2.1.symm.trans (h5 x).2.2.2.2.2⟩, ?_⟩
  simp only [(h5 _).2.2.2.2.2]
  exact (line_of_strip ht (strip_easyAxis hΔ hl hT hI hV hj)).1
end Circle

/-! ### The finite chains -/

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

/-- **(5.13), first equality, on the chains, Δ = 1** (10_axisroots.tex:153-161): for every weak limit μ of the root measures and
every j ≥ 1, μ_{j-1} = μ_{j+1} + (P - M)/2π dx with the two limits P, M of the normal derivative of `vertexD` at y = 0. -/
theorem normal_lap_isotropic {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        ∀ j : ℕ, 1 ≤ j → ∃ P M : ℝ → ℝ,
          (∀ x, Tendsto (deriv (vertexD 1 I j x)) (𝓝[>] 0) (𝓝 (P x)) ∧
            Tendsto (deriv (vertexD 1 I j x)) (𝓝[<] 0) (𝓝 (M x)) ∧
            (P x - M x) / (2*π) = jumpX lineModel (holes (l z b) (T z b)) j x ∧
            jumpX lineModel (holes (l z b) (T z b)) j x = T z b j x - holes (l z b) (T z b) j x) ∧
          lineX (mL μ) ((j:ℝ) - 1) = lineX (mL μ) ((j:ℝ) + 1) +
            volume.withDensity fun x => ENNReal.ofReal ((P x - M x) / (2*π)) := by
  obtain ⟨ψ, hψ, h1⟩ := Chain.diff_isotropic hl hT hI hF hr hn hφ hm hν hz hν'
  exact ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ j hj => normal_lap_line (hl z b) (hT z b) hI (h2 χ μ hχ hμ).2.2 hj⟩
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

/-- **(5.13), first equality, on the chains, Δ > 1** (10_axisroots.tex:153-161), t = arcosh Δ: for every weak limit μ of the root
measures and every j ≥ 1, μ_{j-1} = μ_{j+1} + (P - M)/2π dx with the two limits P, M of the normal derivative of `vertexD` at
y = 0; μ_k is the restriction to the height kt. -/
theorem normal_lap_easyAxis {I : ℕ → Circ → ℝ → ℝ}
    (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ j : ℕ, 1 ≤ j → ∃ P M : Circ → ℝ,
          (∀ x, Tendsto (deriv (vertexD (Real.arcosh Δ) I j x)) (𝓝[>] 0) (𝓝 (P x)) ∧
            Tendsto (deriv (vertexD (Real.arcosh Δ) I j x)) (𝓝[<] 0) (𝓝 (M x)) ∧
            (P x - M x) / (2*π) = jumpX (circleModel Δ hΔ) (holes (l z b) (T z b)) j x ∧
            jumpX (circleModel Δ hΔ) (holes (l z b) (T z b)) j x = T z b j x - holes (l z b) (T z b) j x) ∧
          lineX (mC μ) (((j:ℝ) - 1) * Real.arcosh Δ) = lineX (mC μ) (((j:ℝ) + 1) * Real.arcosh Δ) +
            volume.withDensity fun x => ENNReal.ofReal ((P x - M x) / (2*π)) := by
  obtain ⟨ψ, hψ, h1⟩ := Chain.diff_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz hν'
  exact ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ j hj => normal_lap_circ hΔ (hl z b) (hT z b) hI (h2 χ μ hχ hμ).2.2 hj⟩
end EasyAxis

#print axioms normal_lap_line
#print axioms normal_lap_circ
#print axioms normal_lap_isotropic
#print axioms normal_lap_easyAxis

end XXZ.AnnalsGibbs.TBA.Original
