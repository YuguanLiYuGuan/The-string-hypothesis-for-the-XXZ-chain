import Original56.AxisChain
import Original56.AxisGap

/-!
The strict comparison and the uniform margin of 13b_precision.tex:184-188 for the finite chains, Δ = 1 and Δ > 1.

The potential is that of the weak limits μ of the root measures (1.3) of the joint eigenvectors with the Gibbs law e^{-bE} in the
sectors m_L/L → ν, 0 < ν ≤ 1/2, p_z(b,z) = ν - 1/2.  At every height j t, j ≤ N, and at every offset |y| ≤ ε the edges at
±jt+y dominate the edges at ±it+y, 0 ≤ i < j, i = j mod 2, by at least ε, uniformly for x in a compact set without the zero of
the edge at the height 0.  The margin ε does not depend on the subsequence, the sample or the limit μ.

`offtie_chain_isotropic`, `offtie_chain_easyAxis`: off ties both ends of every strict segment dominate its interior (l. 104-119).

The inputs are (1.6) by the derivation of 10_axisroots.tex:143-175 (`Chain.law_*`), the insertion of 13b_precision.tex:97-120 for
y ≠ 0 (`AxisGap`) and Hopf's lemma at the tie (`TieAxisThm`, `TieAxis`).  No strict bound is assumed.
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

/-- The heights y + (2l-D)t of the interior edges of a segment, 0 < |y| < t, are no multiples of t and smaller in absolute value
than the heights y ± Dt of its ends. -/
theorem strict_heights {t y : ℝ} (y1 : |y| < t) (y0 : 0 < |y|) {D l : ℕ} (l0 : 0 < l) (l1 : l < D) :
    (∀ n : ℤ, y + (2*(l:ℝ) - D) * t ≠ n * t) ∧ |y + (2*(l:ℝ) - D) * t| < |y - D * t| ∧
      |y + (2*(l:ℝ) - D) * t| < |y + D * t| := by
  have ht : 0 < t := y0.trans y1
  have c1 : (1:ℝ) ≤ l := by exact_mod_cast l0
  have c2 : (l:ℝ) + 1 ≤ D := by exact_mod_cast l1
  have d1 := mul_le_mul_of_nonneg_right c1 ht.le
  have d2 := mul_le_mul_of_nonneg_right c2 ht.le
  obtain ⟨y2, y3⟩ := abs_lt.1 y1
  have h1 : |y + (2*(l:ℝ) - D) * t| < D * t - |y| := by
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, abs_lt] <;> constructor <;> nlinarith
  have h2 : ∀ v : ℝ, |v| = D * t → D * t - |y| ≤ |y + v| := fun v hv => by
    have := abs_sub_abs_le_abs_sub v (-y)
    rw [abs_neg, hv, sub_neg_eq_add, add_comm v y] at this
    exact this
  have h3 : |(D:ℝ) * t| = D * t := abs_of_nonneg (by positivity)
  refine ⟨fun n hn => ?_, h1.trans_le ?_, h1.trans_le (h2 _ h3)⟩
  · have e : y = ((n - 2 * l + D : ℤ) : ℝ) * t := by push_cast; linarith
    rw [e, abs_mul, abs_of_pos ht] at y0 y1
    have e1 : |((n - 2 * l + D : ℤ) : ℝ)| < 1 := by by_contra h; nlinarith [not_lt.1 h]
    have e2 : 0 < |((n - 2 * l + D : ℤ) : ℝ)| := pos_of_mul_pos_left y0 ht.le
    rw [← Int.cast_abs] at e1 e2
    have e3 : |n - 2 * (l:ℤ) + D| < 1 := by exact_mod_cast e1
    have e4 : 0 < |n - 2 * (l:ℤ) + D| := by exact_mod_cast e2
    omega
  · rw [sub_eq_add_neg]; exact h2 _ (by rw [abs_neg, h3])

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}

section Isotropic
variable {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ} [∀ L, Nonempty (Sector L (m L))]
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
include hF hr hm hν hν' hn hz

/-- **The uniform margin at the ties of the chain Δ = 1** (13b_precision.tex:184-188) for the potential
V(x,v) = ∫ log|x+iv-ζ| dμ(ζ) of the weak limits μ: 𝓛_v(x) = log|x+iv| - V(x,v-1) - V(x,v+1). -/
theorem margin_chain_isotropic {K : Set ℝ} (hK : IsCompact K) (h0 : (0:ℝ) ∉ K) (N : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        ∀ j ≤ N, ∀ i < j, i % 2 = j % 2 → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
          ε ≤ min (Axis.edgeLine (VL μ) x (j + y)) (Axis.edgeLine (VL μ) x (-j + y)) -
            max (Axis.edgeLine (VL μ) x (i + y)) (Axis.edgeLine (VL μ) x (-i + y)) := by
  obtain ⟨l, T, hl, hT⟩ : ∃ l T : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b)) ∧
      ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b) := by
    choose l T _ _ h1 h2 _ using fun z => lemma_4_1_isotropic z
    exact ⟨l, T, fun z b => (h1 z b).1, fun z b => (h2 z b).1⟩
  obtain ⟨ε, hε, h2⟩ := margin_line (hl z b) (hT z b) rfl hK h0 N
  refine ⟨ε, hε, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, h3⟩ := law_isotropic hl hT hF hr hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, h3.mono fun ω h4 χ μ hχ hμ => ?_⟩
  rw [(h4 χ μ hχ hμ).1]
  exact h2

/-- **Both ends of a strict segment dominate its interior, Δ = 1** (13b_precision.tex:104-119), for every weak limit μ of the root
measures: the segment of length D with the edges at the heights y + 2l - D, 0 ≤ l ≤ D, 0 < |y| < 1, at every x. -/
theorem offtie_chain_isotropic {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        ∀ (x y : ℝ) (D l : ℕ), 0 < |y| → |y| < 1 → 0 < l → l < D →
          Axis.edgeLine (VL μ) x (y + (2*(l:ℝ) - D)) <
            min (Axis.edgeLine (VL μ) x (y - D)) (Axis.edgeLine (VL μ) x (y + D)) := by
  obtain ⟨l, T, hl, hT⟩ : ∃ l T : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b)) ∧
      ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b) := by
    choose l T _ _ h1 h2 _ using fun z => lemma_4_1_isotropic z
    exact ⟨l, T, fun z b => (h1 z b).1, fun z b => (h2 z b).1⟩
  obtain ⟨ψ, hψ, h3⟩ := law_isotropic hl hT hF hr hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, h3.mono fun ω h4 χ μ hχ hμ x y D k y0 y1 k0 k1 => ?_⟩
  rw [(h4 χ μ hχ hμ).1]
  obtain ⟨g1, g2, g3⟩ := strict_heights (t := 1) y1 y0 k0 k1
  simp only [mul_one] at g1 g2 g3
  exact lt_min
    (offtie_isotropic (hl z b) (hT z b) rfl x g1 g2 ⟨-(k:ℤ), .inl (by push_cast; ring)⟩)
    (offtie_isotropic (hl z b) (hT z b) rfl x g1 g3 ⟨(D:ℤ) - k, .inl (by push_cast; ring)⟩)
end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool} [∀ L, Nonempty (Sector L (m L))]
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
include hΔ hF hr hm hν hν' hn hz

/-- **The uniform margin at the ties of the chain Δ > 1** (13b_precision.tex:184-188), t = arcosh Δ, for the potential of the weak
limits μ: 𝓛_v(x) = log|sin((x+iv)/2)| - V(x,v-t) - V(x,v+t). -/
theorem margin_chain_easyAxis {K : Set ℝ} (hK : IsCompact K) (h0 : ∀ x ∈ K, (x : Circ) ≠ 0) (N : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ j ≤ N, ∀ i < j, i % 2 = j % 2 → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε → ε ≤
          min (Axis.edgeCirc (Real.arcosh Δ) (VC μ) x (j * Real.arcosh Δ + y))
              (Axis.edgeCirc (Real.arcosh Δ) (VC μ) x (-(j * Real.arcosh Δ) + y)) -
            max (Axis.edgeCirc (Real.arcosh Δ) (VC μ) x (i * Real.arcosh Δ + y))
              (Axis.edgeCirc (Real.arcosh Δ) (VC μ) x (-(i * Real.arcosh Δ) + y)) := by
  obtain ⟨l, T, hl, hT⟩ : ∃ l T : ℝ → ℝ → ℕ → Circ → ℝ,
      (∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b)) ∧
      ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b) := by
    choose l T _ _ h1 h2 _ using fun z => lemma_4_1_easyAxis hΔ z
    exact ⟨l, T, fun z b => (h1 z b).1, fun z b => (h2 z b).1⟩
  obtain ⟨ε, hε, h2⟩ := margin_circ hΔ (hl z b) (hT z b) rfl rfl hK h0 N
  refine ⟨ε, hε, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, h3⟩ := law_easyAxis hΔ hl hT hF hr hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, h3.mono fun ω h4 χ μ _ hχ hμ => ?_⟩
  rw [(h4 χ μ hχ hμ).1]
  exact h2

/-- **Both ends of a strict segment dominate its interior, Δ > 1** (13b_precision.tex:104-119), t = arcosh Δ, for every weak limit
μ of the root measures: the segment of length D with the edges at the heights y + (2l-D)t, 0 ≤ l ≤ D, 0 < |y| < t, at every x. -/
theorem offtie_chain_easyAxis {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ (x y : ℝ) (D l : ℕ), 0 < |y| → |y| < Real.arcosh Δ → 0 < l → l < D →
          Axis.edgeCirc (Real.arcosh Δ) (VC μ) x (y + (2*(l:ℝ) - D) * Real.arcosh Δ) <
            min (Axis.edgeCirc (Real.arcosh Δ) (VC μ) x (y - D * Real.arcosh Δ))
              (Axis.edgeCirc (Real.arcosh Δ) (VC μ) x (y + D * Real.arcosh Δ)) := by
  obtain ⟨l, T, hl, hT⟩ : ∃ l T : ℝ → ℝ → ℕ → Circ → ℝ,
      (∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b)) ∧
      ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b) := by
    choose l T _ _ h1 h2 _ using fun z => lemma_4_1_easyAxis hΔ z
    exact ⟨l, T, fun z b => (h1 z b).1, fun z b => (h2 z b).1⟩
  obtain ⟨ψ, hψ, h3⟩ := law_easyAxis hΔ hl hT hF hr hm hν hν' hn hz hφ
  refine ⟨ψ, hψ, h3.mono fun ω h4 χ μ _ hχ hμ x y D k y0 y1 k0 k1 => ?_⟩
  rw [(h4 χ μ hχ hμ).1]
  obtain ⟨g1, g2, g3⟩ := strict_heights y1 y0 k0 k1
  exact lt_min
    (offtie_easyAxis hΔ (hl z b) (hT z b) rfl rfl x g1 g2 ⟨-(k:ℤ), .inl (by push_cast; ring)⟩)
    (offtie_easyAxis hΔ (hl z b) (hT z b) rfl rfl x g1 g3 ⟨(D:ℤ) - k, .inl (by push_cast; ring)⟩)
end EasyAxis

end XXZ.AnnalsGibbs.TBA.Original.Chain

#print axioms XXZ.AnnalsGibbs.TBA.Original.Chain.offtie_chain_isotropic
#print axioms XXZ.AnnalsGibbs.TBA.Original.Chain.offtie_chain_easyAxis
#print axioms XXZ.AnnalsGibbs.TBA.Original.Chain.margin_chain_isotropic
#print axioms XXZ.AnnalsGibbs.TBA.Original.Chain.margin_chain_easyAxis
