import Original56.AxisEdgesB

/-!
(5.3) for the finite chains with Δ ≥ 1 (10_axisroots.tex:1-152), t = 1 for Δ = 1 and t = arcosh Δ for Δ > 1.

Lemma 5.2 needs G_n(y) > 0 of (5.5).  The text takes it from Proposition 3.2 on the left child; here it is `gap_isotropic`,
`gap_easyAxis`, not the positivity of the densities.  Lemma 5.2, (5.6), Lemma 5.3 and the summable errors on the circle then give
E_n = 0, E_n(x,y) = I_{n+1}(x,y) - V(nt+y) + V(nt-y), at almost every point for every weak limit of the root measures
(`line_zero_pos`, `circ_zero_pos`).

* `diff_isotropic`, `diff_easyAxis`: every weak limit μ is conjugation invariant, has mass ν, and its potential V satisfies the
  two formulas of lines 146-152 for V((j-1)t+y) - V((j+1)t+y), at almost every (x,y), |y| < t.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original

/-- Reflection of the height at t/2. -/
theorem ae_turn {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] (t : ℝ) {P : X × ℝ → Prop}
    (h : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), P p) : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), P (p.1, t - p.2) :=
  ((MeasurePreserving.id μ).prod (Measure.measurePreserving_sub_left (volume : Measure ℝ) t)).quasiMeasurePreserving.ae h

/-- A statement at almost every (x,y), 0 < y < t, for the restricted product measure and for x = pr(x'), sec a section of pr. -/
theorem ae_strip {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ] {κ : Measure Y} [SFinite κ]
    {sec : X → Y} {pr : Y → X} (hs : QuasiMeasurePreserving sec μ κ) (hp : ∀ x, pr (sec x) = x) {t : ℝ}
    {P : X → ℝ → Prop} (h : ∀ᵐ p ∂(κ.prod (volume : Measure ℝ)), 0 < p.2 → p.2 < t → P (pr p.1) p.2) :
    ∀ᵐ p ∂(μ.prod (volume.restrict (Ioo (0:ℝ) t))), P p.1 p.2 := by
  have h1 : QuasiMeasurePreserving (Prod.map sec (id : ℝ → ℝ)) (μ.prod (volume.restrict (Ioo (0:ℝ) t)))
      (κ.prod volume) :=
    hs.prodMap ⟨measurable_id.aemeasurable, by rw [Measure.map_id]; exact Measure.restrict_le_self.absolutelyContinuous⟩
  filter_upwards [h1.ae h, Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 t) measurableSet_Ioo)] with p a1 a2
  have a3 := a1 a2.1 a2.2
  rwa [Prod.map_fst, Prod.map_snd, hp] at a3

namespace Chain
open Bridge Bridge.Steps
open Lim Seg Plane Ang Inv Har
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open scoped LogQuad

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
  [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
include hl hT hI hF hr hm hν hn hz hφ

/-- **(5.3) for the finite chains, Δ = 1** (10_axisroots.tex:1-152).  Along a further subsequence and for almost every sequence of
samples every weak limit μ of the root measures is conjugation invariant, has mass ν, and its potential V satisfies at almost
every (x,y), |y| < 1, for all j ≥ 1: V(j-1+y) - V(j+1+y) is I_j(x,y) - I_{j+1}(x,1+y) for y < 0 and
-I_{j+2}(x,y) - I_{j+1}(x,1-y) for y > 0. -/
theorem diff_isotropic (hν' : ν ≤ 1/2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        (μ : Measure (OnePoint ℂ)).map (OnePoint.map (starRingEnd ℂ)) = μ ∧ (μ : Measure (OnePoint ℂ)).real univ = ν ∧
        ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
          (-1 < p.2 → p.2 < 0 →
            VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) = I j p.1 p.2 - I (j+1) p.1 (1 + p.2)) ∧
          (0 < p.2 → p.2 < 1 →
            VL μ p.1 ((j:ℝ) - 1 + p.2) - VL μ p.1 ((j:ℝ) + 1 + p.2) = -I (j+2) p.1 p.2 - I (j+1) p.1 (1 - p.2)) := by
  obtain ⟨ψ, hψ, h1⟩ := exponents_isotropic hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, κ, h3⟩ := h2 χ μ hχ hμ
  have hG : ∀ x : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < 1 → 0 < lineHeights.G I n x y := fun x n hn y y0 y1 =>
    gap_isotropic (hl z b) (hT z b) hI hn x y0 y1
  have hM := momentum_line hl hT hI
  obtain ⟨hH, hp⟩ := holes_line hl hT b z
  have h4 := line_zero_pos c1 (c2.trans_le hν') hH hp (fun K hK => lemma_4_2_isotropic (hl z b) (hT z b) hK) hM hG
  have h5 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), 0 < p.2 → p.2 < 1 → ∀ n : ℕ, 1 ≤ n →
      lineHeights.E (VL μ) I n p.1 p.2 = 0 := by
    filter_upwards [h3, ae_turn (μ := volume) 1 h3, h4] with p a1 a2 a3 y0 y1
    exact a3 y0 y1 (propagates_exp (fun n hn => hG p.1 n hn _ y0 y1) (a1 y0 y1))
      (propagates_exp (fun n hn => hG p.1 n hn _ (by linarith) (by linarith))
        (a2 (show 0 < 1 - p.2 by linarith) (show 1 - p.2 < 1 by linarith)))
  have h6 := ae_strip (P := fun x y => ∀ n : ℕ, 1 ≤ n → lineHeights.E (VL μ) I n x y = 0)
    (QuasiMeasurePreserving.id (volume : Measure ℝ)) (pr := id) (fun _ => rfl) h5
  have h7 := lineHeights.vertex_ae (V := VL μ) (fun x u => VL_even c1 x u)
    (fun n hn x y hy => hM.odd lineHeights hH (fun y x => KiL_odd _ y x) hn x hy) hM.one
    fun n hn => h6.mono fun p hp => hp n hn
  rw [show lineHeights.t = 1 from rfl] at h7
  exact ⟨c1, c2, by simpa only [mul_one] using h7⟩
end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
  [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
include hl hT hI hF hr hm hν hn hz hφ

/-- **(5.3) for the finite chains, Δ > 1** (10_axisroots.tex:1-152), t = arcosh Δ: every weak limit μ of the root measures is
conjugation invariant, has mass ν, and at almost every (x,y), |y| < t, for all j ≥ 1, V((j-1)t+y) - V((j+1)t+y) is
I_j(x,y) - I_{j+1}(x,t+y) for y < 0 and -I_{j+2}(x,y) - I_{j+1}(x,t-y) for y > 0. -/
theorem diff_easyAxis (hν' : ν ≤ 1/2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        μ.map conjCyl = μ ∧ μ.real univ = ν ∧
        ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)), ∀ j : ℕ, 1 ≤ j →
          (-Real.arcosh Δ < p.2 → p.2 < 0 →
            VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
              I j p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ + p.2)) ∧
          (0 < p.2 → p.2 < Real.arcosh Δ →
            VC μ p.1 (((j:ℝ) - 1) * Real.arcosh Δ + p.2) - VC μ p.1 (((j:ℝ) + 1) * Real.arcosh Δ + p.2) =
              -I (j+2) p.1 p.2 - I (j+1) p.1 (Real.arcosh Δ - p.2)) := by
  obtain ⟨ψ, hψ, h1⟩ := exponents_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, κ, h3⟩ := h2 χ μ hχ hμ
  have hG : ∀ x : Circ, ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ, 0 < y → y < Real.arcosh Δ → 0 < (circHeights Δ hΔ).G I n x y :=
    fun x n hn y y0 y1 => gap_easyAxis hΔ (hl z b) (hT z b) hI hn x y0 y1
  have hM := momentum_circle hΔ hl hT hI
  obtain ⟨hH, hp⟩ := holes_circ hΔ hl hT b z
  have h4 := circ_zero_period hΔ (c2.trans_le hν') hH hp (lemma_4_2_easyAxis hΔ (hl z b) (hT z b)) hM hG
  have h5 : ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)), 0 < p.2 → p.2 < Real.arcosh Δ →
      ∀ n : ℕ, 1 ≤ n → (circHeights Δ hΔ).E (VC μ) I n (p.1 : Circ) p.2 = 0 := by
    filter_upwards [h3, ae_turn (Real.arcosh Δ) h3, h4] with p a1 a2 a3 y0 y1
    have z0 : 0 < Real.arcosh Δ - p.2 := by linarith
    have z1 : Real.arcosh Δ - p.2 < Real.arcosh Δ := by linarith
    exact a3 y0 y1 (propagates_exp (fun n hn => hG p.1 n hn _ y0 y1) (a1 y0 y1))
      (propagates_exp (fun n hn => hG p.1 n hn _ z0 z1) (a2 z0 z1))
  have h6 := ae_strip (P := fun x y => ∀ n : ℕ, 1 ≤ n → (circHeights Δ hΔ).E (VC μ) I n x y = 0) secC_qmp secC_coe h5
  exact ⟨c1, c2, (circHeights Δ hΔ).vertex_ae (V := VC μ) (fun x u => VC_even c1 x u)
    (fun n hn x y hy => hM.odd (circHeights Δ hΔ) hH (fun y x => KiC_odd _ y x) hn x hy) hM.one
    fun n hn => h6.mono fun p hp => hp n hn⟩
end EasyAxis
end Chain

#print axioms ae_strip
#print axioms Chain.diff_isotropic
#print axioms Chain.diff_easyAxis

end XXZ.AnnalsGibbs.TBA.Original
