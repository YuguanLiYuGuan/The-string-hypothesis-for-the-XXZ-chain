import Bridge.StepsAxisSeg
import Bridge.SixChainAxis
import Bridge.SixChainIso

/-! Lemma 5.2. Input data are a sequence of physical sectors, a fixed
basis with its polynomial factorisation and a subsequence. The equilibrium
and height functions and the real field are supplied internally.
Uses StepsAxisSeg and StepsBase at the 8319113a snapshot. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Har
open XXZ.AnnalsGibbs.TBA.Inv
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)
open Gibbs.Bond (pressure)
open scoped LogQuad
set_option maxHeartbeats 1200000
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g ν : ℝ}

theorem actual_isotropic {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hu : ν ≤ 1/2) (b : ℝ) :
    ∃ z, z ≤ 0 ∧ HasDerivAt (pressure b 1) (ν-1/2) z ∧
    ∃ (l T : ℝ → ℝ → ℕ → ℝ → ℝ) (I : ℕ → ℝ → ℝ → ℝ),
    (∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b)) ∧
    (∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b)) ∧
    DataLine (lineModel.XAx (holes (l z b) (T z b))) I ∧
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        (μ : Measure (OnePoint ℂ)).map (OnePoint.map (starRingEnd ℂ)) = μ ∧ (μ : Measure (OnePoint ℂ)).real univ = ν ∧
        ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))), lineHeights.Propagates (VL μ) I p.1 p.2 := by
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := Gibbs.Bond.field_unique b 1 hν hu
  obtain ⟨l₀,T₀,u,v,_⟩ := Main.lemma_4_1_isotropic 0
  obtain ⟨l,T,hu₀,hv₀,-,-⟩ := Main.family_line (z:=0) (b:=0) (l₀:=l₀ 0) (T₀:=T₀ 0)
    ⟨(u 0).1,(u 0).2.1⟩ ⟨(v 0).1,(v 0).2.1⟩
  have hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b) := by
    intro z b
    exact Main.nonlinear_iff.2 (hu₀ z b)
  have hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b) := by
    intro z b
    exact Main.linear_iff.2 (hv₀ z b)
  obtain ⟨I,hI⟩ := data_isotropic hl hT b z
  exact ⟨z,hz,hz',l,T,I,hl,hT,hI,propagate_isotropic hl hT hI hF hr hn hφ hm hν hz' (by linarith)⟩

#print axioms actual_isotropic

theorem actual_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hu : ν ≤ 1/2) (b : ℝ) :
    ∃ z, z ≤ 0 ∧ HasDerivAt (pressure b Δ) (ν-1/2) z ∧
    ∃ (l T : ℝ → ℝ → ℕ → Circ → ℝ) (I : ℕ → Circ → ℝ → ℝ),
    (∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b)) ∧
    (∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) ∧
    DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I ∧
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        μ.map conjCyl = μ ∧ μ.real univ = ν ∧
        ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))),
          (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2 := by
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := Gibbs.Bond.field_unique b Δ hν hu
  obtain ⟨l₀,T₀,u,v,_⟩ := Main.lemma_4_1_easyAxis hΔ rfl 0
  obtain ⟨l,T,hu₀,hv₀,-,-⟩ := Main.family_circle hΔ rfl (z:=0) (b:=0) (l₀:=l₀ 0) (T₀:=T₀ 0)
    ⟨(u 0).1,(u 0).2.1⟩ ⟨(v 0).1,(v 0).2.1⟩
  have hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b) := by
    intro z b
    rw [← Main.sCir_eq]; exact Main.nonlinear_iff.2 (hu₀ z b)
  have hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b) := by
    intro z b
    rw [← Main.sCir_eq]; exact Main.linear_iff.2 (hv₀ z b)
  obtain ⟨I,hI⟩ := data_easyAxis hΔ hl hT b z
  exact ⟨z,hz,hz',l,T,I,hl,hT,hI,propagate_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz' (by linarith)⟩

#print axioms actual_easyAxis

end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
