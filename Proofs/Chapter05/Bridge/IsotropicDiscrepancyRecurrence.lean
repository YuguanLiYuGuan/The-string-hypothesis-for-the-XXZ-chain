import Bridge.StepsAxisLim
import AnnalsGibbs.ClaudeTBAGapC3
import AnnalsGibbs.ClaudeTBATie

/-!
Section 5.2 for the finite chains, first part (10_axisroots.tex:5-92 and 139-141), for Δ = 1 and Δ > 1.

The samples of the length L are the joint eigenvectors i of the sector N = m_L with the Gibbs law e^{-bE}, b real, m_L/L → ν and
p_z(b,z) = ν - 1/2; the chains are periodic with a twist or open with two end fields.  r L i are the roots of the Q-functions
with the losses of degree, and μ_L = (rL)⁻¹ Σ_i δ_{w_i} is (1.3).  Every subsequence φ of the lengths has a further one φ∘ψ such
that for almost every sequence ω of samples in the product of the sample spaces the statements hold for every weak limit μ of μ_L
along a further subsequence χ (09_segments.tex:37-45).  Weak convergence is on the sphere for Δ = 1, and for Δ > 1 on the cylinder
with its two ends, that is on the sphere after w ↦ e^{iw} (`sph`).

V is the potential of μ (`VL μ`, `VC μ`), I_n are the functions of (3.16), t = 1 for Δ = 1 and t = arcosh Δ for Δ > 1,
E_n(x,y) = I_{n+1}(x,y) - V(x,nt+y) + V(x,nt-y) (`Heights.E`), and G_n is given by (5.5) (`Heights.G`).  There is no premise on
the chain.

* `exists_weak_*`: weak limits exist along a subsequence of every sequence of samples.
* `odd_*`, `interior_*`, `exponents_*`: the statements before Lemma 5.2 and in its proof (10_axisroots.tex:5-19, 25-27).
* `propagate_*`: Lemma 5.2.
* `wrong_*`: (5.6).
* `zero_*`: E_n = 0 almost everywhere, for ν ≤ 1/2.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv Har
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc VL VC ULine UCirc)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open scoped LogQuad

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}

/-- The measure μ_L of (1.3) in the space of the finite measures with the weak topology. -/
def rootF {E : Type*} [MeasurableSpace E] {n : ℕ} (N : ℕ) (r : Fin n → E) : FiniteMeasure E := ⟨rootM N r, inferInstance⟩

/-- The number of the roots divided by rL tends to ν. -/
theorem mass_lim (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {ρ : ℕ} (hρ : 0 < ρ) :
    Tendsto (fun L => ((ρ * m L : ℕ) : ℝ) / ((ρ * L : ℕ) : ℝ)) atTop (𝓝 ν) :=
  hn.congr fun L => by push_cast; rw [mul_div_mul_left _ _ (by positivity)]

/-! ### Δ = 1 -/

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I)

include hl hT in
theorem holes_line (b z : ℝ) : (∀ n, BM (holes (l z b) (T z b) (n+1))) ∧ ∀ n x, 0 < holes (l z b) (T z b) (n+1) x := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  exact Axis.holes_data lineModel (by rw [hs]; exact hl z b) (by rw [hs]; exact hT z b)

include hl hT hI in
theorem momentum_line : lineHeights.Momentum (holes (l z b) (T z b)) I :=
  (Axis.dataLine_iff fun n => (Axis.line_holes (hl z b) (hT z b) n).2).1 hI

include hl hT hI in
/-- 10_axisroots.tex:8-9, Δ = 1: E_n is odd in y, |y| < 1, for every function V. -/
theorem odd_isotropic (V₀ : ℝ → ℝ → ℝ) (x : ℝ) {y : ℝ} (hy : |y| < 1) (n : ℕ) :
    lineHeights.E V₀ I n x (-y) = -lineHeights.E V₀ I n x y :=
  lineHeights.E_neg (fun _ hn _ hy => (momentum_line hl hT hI).odd lineHeights (holes_line hl hT b z).1
    (fun y x => KiL_odd 1 y x) hn x hy) hy n

/-- 10_axisroots.tex:9-10, Δ = 1: for 0 < y < 1 the segment (0,n+1) with the heights u_l = y + 2l-n-1 has its interior maximum of
log|φ(x+iu_l)| at l = n only, one step from the right end, and both end values are larger; x ≠ 0. -/
theorem interior_isotropic {x y : ℝ} (hx : x ≠ 0) (h0 : 0 < y) (hy : y < 1) {n : ℕ} (hn : 1 ≤ n) :
    (∀ l : ℕ, 1 ≤ l → l < n → ULine x (y + (2*(l:ℝ) - (n+1)) * 1) < ULine x (y + (2*(n:ℝ) - (n+1)) * 1)) ∧
      ULine x (y + (2*(n:ℝ) - (n+1)) * 1) < ULine x (y + (2*((0:ℕ):ℝ) - (n+1)) * 1) ∧
      ULine x (y + (2*(n:ℝ) - (n+1)) * 1) < ULine x (y + (2*((n+1 : ℕ):ℝ) - (n+1)) * 1) :=
  lineHeights.interior_max_U (fun _ hu => aLine_pos hu x) Axis.ULine_even (Axis.ULine_cont0 hx) h0 hy hn

variable {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ)

include hF hr hn hφ in
/-- **Weak limits exist**, Δ = 1 (09_segments.tex:1-5): every sequence of samples has a subsequence along which the measures μ_L
converge weakly on the sphere and their potentials converge almost everywhere. -/
theorem exists_weak_isotropic (ω : ∀ k, Sector (φ k) (m (φ k))) :
    ∃ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ ∧
      Tendsto (fun k => rootF ((ends per a g).r * φ (χ k)) (r (φ (χ k)) (ω (χ k)))) atTop (𝓝 μ) ∧
      ∀ᵐ p : ℝ × ℝ, Tendsto (fun k => VL (rootM ((ends per a g).r * φ (χ k)) (r (φ (χ k)) (ω (χ k)))) p.1 p.2) atTop
        (𝓝 (VL μ p.1 p.2)) := by
  obtain ⟨χ, μ, hχ, h1, -, -, h2⟩ := comp_line (m := fun k => rootF ((ends per a g).r * φ k) (r (φ k) (ω k)))
    (fun k => rootM_conj _ conj_cont.measurable (conj_isotropic hF hr _ _))
    (((mass_lim hn (ends per a g).r_pos).comp hφ.tendsto_atTop).congr fun k => (rootM_univ _ _).symm)
  exact ⟨χ, μ, hχ, h1, h2⟩

variable [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
include hl hT hI hF hr hm hν hn hz hφ

/-- **The limits in the proof of Lemma 5.2 along almost every sample sequence**, Δ = 1 (10_axisroots.tex:9-19, 25-27).  Every weak
limit μ is conjugation invariant and has mass ν.  Along a further subsequence θ, at almost every x + iy with 0 < y < 1 and for
the segment (0,n+1) with w = x + iy - (n+1)i, n ≥ 1: ξ = 0, a_L = p_{0n} - 1 and [Z_{0,n+1}] → E_n(y); for n ≥ 2 also
[a_L] → -G_n(y), [Z_{0n}] → -E_{n-1}(1-y), and p_{0n} = 1 + O(e^{-γrL}) with some γ > 0, G_n(y) ≥ γ (`Exponents`). -/
theorem exponents_isotropic (hν' : ν < 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        (μ : Measure (OnePoint ℂ)).map (OnePoint.map (starRingEnd ℂ)) = μ ∧ (μ : Measure (OnePoint ℂ)).real univ = ν ∧
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ κ : ℕ → ℝ, ∀ᵐ p : ℝ × ℝ, 0 < p.2 → p.2 < 1 → ∀ n : ℕ, 1 ≤ n →
          let L := fun k => φ (ψ (χ (θ k)))
          let w := wL (p.1, p.2 - (n+1)*1)
          Exponents lineHeights (fun k => (((ends per a g).r * L k : ℕ) : ℝ)) κ
            (fun k l => (ends per a g).h id (fun _ => 1) Complex.I (L k) l w)
            (fun k => vert (Qline (r (L k) (ω (χ (θ k))))) 1 w) (VL μ) I n p.1 p.2 := by
  have hρ := (ends per a g).r_pos
  obtain ⟨ψ, hψ, h1⟩ := exponents_seq lineHeights (mX := volume) (pr := id) (holes_line hl hT b z).1 (momentum_line hl hT hI)
    (fun y x => KiL_odd 1 y x) Axis.ULine_even (gibbsD 1 per a g V b) hρ isClosed_singleton (measure_singleton 0)
    (e := fun L => (ends per a g).h id (fun _ => 1) Complex.I L) (Q := fun L i => Qline (r L i))
    (F := fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i))
    (Vr := fun L i => VL (rootM ((ends per a g).r * L) (r L i))) (κr := fun L i => κline ((ends per a g).r * L) (r L i))
    (edge_axis lineHeights (pr := id) (η := Complex.I) Measure.AbsolutelyContinuous.rfl differentiable_id
      (differentiable_const _) rfl one_ne_zero
      ⟨1, one_ne_zero⟩ (fun w l => id_edge w l) (ends per a g))
    (fun L i => (ae_not_root (mX := volume) fun k => (r L i k).elim 0 Complex.im).mono fun p hp =>
      Qline_lg _ (r L i) fun k h1 => hp k (by rw [h1]; simp [wL]))
    (hol_isotropic hF hr) (fun _ hD => rate_isotropic hF hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD)
    (lim_isotropic hF hr hm hl hT hν hν' hn hz hI) hφ
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, h3⟩ := weak_line
    (M := fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k))))
    (fun k => rootM_conj _ conj_cont.measurable (conj_isotropic hF hr _ _))
    (((mass_lim hn hρ).comp (hφ.comp (hψ.comp hχ)).tendsto_atTop).congr fun k => (rootM_univ _ _).symm) hμ
  exact ⟨c1, c2, θ, hθ, _, h2 (χ ∘ θ) (VL μ) (hχ.comp hθ) (fun x u => VL_even c1 x u) h3⟩

/-- **Lemma 5.2 for the finite chains, Δ = 1** (10_axisroots.tex:21-30): for every weak limit μ, which is conjugation invariant
and has mass ν, at almost every (x,y), 0 < y < 1, and for all n ≥ 2: E_{n-1}(1-y) ≠ 0 implies E_n(y) ≤ -G_n(y), with equality if
E_{n-1}(1-y) < 0 (`Propagates`). -/
theorem propagate_isotropic (hν' : ν < 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        (μ : Measure (OnePoint ℂ)).map (OnePoint.map (starRingEnd ℂ)) = μ ∧ (μ : Measure (OnePoint ℂ)).real univ = ν ∧
        ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))), lineHeights.Propagates (VL μ) I p.1 p.2 := by
  obtain ⟨hH, hp⟩ := holes_line hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := exponents_isotropic hl hT hI hF hr hn hφ hm hν hz hν'
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, κ, h3⟩ := h2 χ μ hχ hμ
  exact ⟨c1, c2, propagates_ae lineHeights (mX := volume) (pr := id) (sec := id) hH hp (momentum_line hl hT hI)
    (fun y x => KiL_odd 1 y x) Axis.ULine_even (fun x u => VL_even c1 x u) (QuasiMeasurePreserving.id _) (fun _ => rfl)
    (h3.mono fun p h4 h0 hy n hn => ((h4 h0 hy n (by omega)).2.2 hn).1.exists)⟩

/-- **(5.6) for the finite chains, Δ = 1** (10_axisroots.tex:32-40): for every weak limit μ, at almost every (x,y), 0 < y < 1: if
E_{n₀}(y) ≠ 0, y_{n₀} = y and y_{n+1} = 1 - y_n, then V(n+y_n) - V(n-y_n) = I_{n+1}(x,y_n) + G_n(y_n) for all n ≥ n₀ + 2. -/
theorem wrong_isotropic (hν' : ν < 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))), ∀ n₀ : ℕ, 1 ≤ n₀ →
          lineHeights.E (VL μ) I n₀ p.1 p.2 ≠ 0 → ∀ n : ℕ, n₀ + 2 ≤ n →
          let y := lineHeights.alt n₀ n p.2
          VL μ p.1 (n*1 + y) - VL μ p.1 (n*1 - y) = I (n+1) p.1 y + lineHeights.G I n p.1 y := by
  obtain ⟨hH, hp⟩ := holes_line hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := propagate_isotropic hl hT hI hF hr hn hφ hm hν hz hν'
  exact ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => wrong_ae lineHeights hH hp (momentum_line hl hT hI) (h2 χ μ hχ hμ).2.2⟩

/-- **E_n = 0 for the finite chains, Δ = 1** (10_axisroots.tex:88-141), 0 < ν ≤ 1/2: for every weak limit μ, at almost every
(x,y), 0 < y < 1, for all n ≥ 1: E_n(y) = 0, that is I_{n+1}(x,y) = V(x+i(n+y)) - V(x+i(n-y)). -/
theorem zero_isotropic (hν' : ν ≤ 1/2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : FiniteMeasure (OnePoint ℂ)), StrictMono χ →
        Tendsto (fun k => rootF ((ends per a g).r * φ (ψ (χ k))) (r (φ (ψ (χ k))) (ω (χ k)))) atTop (𝓝 μ) →
        ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))), ∀ n : ℕ, 1 ≤ n →
          lineHeights.E (VL μ) I n p.1 p.2 = 0 := by
  obtain ⟨hH, hp⟩ := holes_line hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := propagate_isotropic hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ hχ hμ => ?_⟩
  obtain ⟨c1, c2, h3⟩ := h2 χ μ hχ hμ
  refine ae_all_iff.2 fun n => ?_
  by_cases h4 : 1 ≤ n
  · exact (Axis.line_E_zero c1 (c2.trans_le hν') hH hp (fun K hK => lemma_4_2_isotropic (hl z b) (hT z b) hK)
      (momentum_line hl hT hI) h3 h4).mono fun p h5 _ => h5
  · exact ae_of_all _ fun p h5 => absurd h5 h4
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I)

include hΔ hl hT in
theorem holes_circ (b z : ℝ) : (∀ n, BM (holes (l z b) (T z b) (n+1))) ∧ ∀ n x, 0 < holes (l z b) (T z b) (n+1) x :=
  Axis.holes_data (circleModel Δ hΔ) (hl z b) (hT z b)

include hl hT hI in
theorem momentum_circle : (circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I :=
  (Axis.dataCirc_iff hΔ (Axis.circ_holes hΔ (hl z b) (hT z b))).1 hI

include hl hT hI in
/-- 10_axisroots.tex:8-9, Δ > 1: E_n is odd in y, |y| < t, for every function V. -/
theorem odd_easyAxis (V₀ : Circ → ℝ → ℝ) (x : Circ) {y : ℝ} (hy : |y| < Real.arcosh Δ) (n : ℕ) :
    (circHeights Δ hΔ).E V₀ I n x (-y) = -(circHeights Δ hΔ).E V₀ I n x y :=
  (circHeights Δ hΔ).E_neg (fun _ hn _ hy => (momentum_circle hΔ hl hT hI).odd (circHeights Δ hΔ) (holes_circ hΔ hl hT b z).1
    (fun y x => KiC_odd (Real.arcosh Δ) y x) hn x hy) hy n

include hΔ in
/-- 10_axisroots.tex:9-10, Δ > 1: for 0 < y < t the segment (0,n+1) with the heights u_l = y + (2l-n-1)t has its interior maximum
of log|φ(x+iu_l)| at l = n only, one step from the right end, and both end values are larger; x ≠ 0. -/
theorem interior_easyAxis {x : Circ} {y : ℝ} (hx : x ≠ 0) (h0 : 0 < y) (hy : y < Real.arcosh Δ) {n : ℕ} (hn : 1 ≤ n) :
    let t := Real.arcosh Δ
    (∀ l : ℕ, 1 ≤ l → l < n → UCirc x (y + (2*(l:ℝ) - (n+1)) * t) < UCirc x (y + (2*(n:ℝ) - (n+1)) * t)) ∧
      UCirc x (y + (2*(n:ℝ) - (n+1)) * t) < UCirc x (y + (2*((0:ℕ):ℝ) - (n+1)) * t) ∧
      UCirc x (y + (2*(n:ℝ) - (n+1)) * t) < UCirc x (y + (2*((n+1 : ℕ):ℝ) - (n+1)) * t) :=
  (circHeights Δ hΔ).interior_max_U (fun _ hu => aCirc_pos hu x) Axis.UCirc_even (Axis.UCirc_cont0 hx) h0 hy hn

variable {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ)

include hF hr hn hφ in
/-- **Weak limits exist**, Δ > 1 (09_segments.tex:1-5): every sequence of samples has a subsequence along which the measures μ_L
converge weakly on the cylinder with its two ends and their potentials converge almost everywhere. -/
theorem exists_weak_easyAxis (ω : ∀ k, Sector (φ k) (m (φ k))) :
    ∃ (χ : ℕ → ℕ) (μ : Measure Cyl) (_ : IsFiniteMeasure μ), StrictMono χ ∧
      Tendsto (fun k => sph (rootM ((ends per a g).r * φ (χ k)) (cyl ∘ r (φ (χ k)) (ω (χ k))))) atTop (𝓝 (sph μ)) ∧
      ∀ᵐ p ∂((volume : Measure Circ).prod (volume : Measure ℝ)),
        Tendsto (fun k => VC (rootM ((ends per a g).r * φ (χ k)) (cyl ∘ r (φ (χ k)) (ω (χ k)))) p.1 p.2) atTop
          (𝓝 (VC μ p.1 p.2)) := by
  obtain ⟨χ, μ, hμ, hχ, h1, -, -, h2⟩ := comp_circ (m := fun k => rootM ((ends per a g).r * φ k) (cyl ∘ r (φ k) (ω k)))
    (fun k => rootM_conj _ Axis.meas_conjCyl (conj_easyAxis hF hr _ _))
    (((mass_lim hn (ends per a g).r_pos).comp hφ.tendsto_atTop).congr fun k => (rootM_univ _ _).symm)
  exact ⟨χ, μ, hμ, hχ, h1, h2⟩

variable [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
include hl hT hI hF hr hm hν hn hz hφ

/-- **The limits in the proof of Lemma 5.2 along almost every sample sequence**, Δ > 1 (10_axisroots.tex:9-19, 25-27).  Every weak
limit μ is conjugation invariant and has mass ν.  Along a further subsequence θ, at almost every x + iy with 0 < x ≤ 2π,
0 < y < t and for the segment (0,n+1) with w = x + iy - (n+1)it, n ≥ 1: ξ = 0, a_L = p_{0n} - 1 and [Z_{0,n+1}] → E_n(y); for
n ≥ 2 also [a_L] → -G_n(y), [Z_{0n}] → -E_{n-1}(t-y), and p_{0n} = 1 + O(e^{-γrL}) with some γ > 0, G_n(y) ≥ γ (`Exponents`). -/
theorem exponents_easyAxis (hν' : ν < 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        μ.map conjCyl = μ ∧ μ.real univ = ν ∧
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ κ : ℕ → ℝ, ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)),
          0 < p.2 → p.2 < Real.arcosh Δ → ∀ n : ℕ, 1 ≤ n →
          let L := fun k => φ (ψ (χ (θ k)))
          let w := wL (p.1, p.2 - (n+1)*Real.arcosh Δ)
          Exponents (circHeights Δ hΔ) (fun k => (((ends per a g).r * L k : ℕ) : ℝ)) κ
            (fun k l => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (L k) l w)
            (fun k => vert (Qcirc (r (L k) (ω (χ (θ k))))) (Real.arcosh Δ) w) (VC μ) I n (p.1 : Circ) p.2 := by
  have hρ := (ends per a g).r_pos
  obtain ⟨ψ, hψ, h1⟩ := exponents_seq (circHeights Δ hΔ) (mX := volume.restrict (Ioc (0:ℝ) (2*π))) (pr := fun x : ℝ => (x : Circ))
    (holes_circ hΔ hl hT b z).1 (momentum_circle hΔ hl hT hI) (fun y x => KiC_odd (Real.arcosh Δ) y x) Axis.UCirc_even
    (gibbsD Δ per a g V b) hρ (isClosed_eq Real.continuous_sin continuous_const) sin_null
    (e := fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Q := fun L i => Qcirc (r L i))
    (F := fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i))
    (Vr := fun L i => VC (rootM ((ends per a g).r * L) (cyl ∘ r L i))) (κr := fun L i => κcirc ((ends per a g).r * L) (r L i))
    (edge_axis (circHeights Δ hΔ) (pr := fun x : ℝ => (x : Circ)) (η := Real.arcosh Δ * Complex.I)
      Measure.restrict_le_self.absolutelyContinuous Complex.differentiable_sin Complex.differentiable_cos Complex.sin_zero
      (by simp) ⟨π/2, by simp⟩ (fun w l => sin_edge (Real.arcosh Δ) w l) (ends per a g))
    (fun L i => (ae_not_root (mX := volume.restrict (Ioc (0:ℝ) (2*π)))
        fun k => Sum.elim Complex.im (fun _ => (0:ℝ)) (r L i k)).mono fun p hp =>
      Qcirc_lg _ (r L i) (meas_kerCyl _ _) fun k => by
        have h1 := hp k
        generalize r L i k = s at h1
        rcases s with w' | b
        · exact h1
        · simp)
    (hol_easyAxis hF hr) (fun _ hD => rate_easyAxis hF hΔ hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD)
    (lim_easyAxis hF hr hΔ hm hl hT hν hν' hn hz hI) hφ
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, h3⟩ := weak_circ (M := fun k => rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))
    (fun k => rootM_conj _ Axis.meas_conjCyl (conj_easyAxis hF hr _ _))
    (((mass_lim hn hρ).comp (hφ.comp (hψ.comp hχ)).tendsto_atTop).congr fun k => (rootM_univ _ _).symm) hμ
  exact ⟨c1, c2, θ, hθ, _, h2 (χ ∘ θ) (VC μ) (hχ.comp hθ) (fun x u => VC_even c1 x u) h3⟩

/-- **Lemma 5.2 for the finite chains, Δ > 1** (10_axisroots.tex:21-30): for every weak limit μ, which is conjugation invariant
and has mass ν, at almost every (x,y), 0 < y < t, and for all n ≥ 2: E_{n-1}(t-y) ≠ 0 implies E_n(y) ≤ -G_n(y), with equality if
E_{n-1}(t-y) < 0 (`Propagates`). -/
theorem propagate_easyAxis (hν' : ν < 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        μ.map conjCyl = μ ∧ μ.real univ = ν ∧
        ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))),
          (circHeights Δ hΔ).Propagates (VC μ) I p.1 p.2 := by
  obtain ⟨hH, hp⟩ := holes_circ hΔ hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := exponents_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz hν'
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, θ, hθ, κ, h3⟩ := h2 χ μ hχ hμ
  exact ⟨c1, c2, propagates_ae (circHeights Δ hΔ) (mX := volume.restrict (Ioc (0:ℝ) (2*π))) (pr := fun x : ℝ => (x : Circ))
    (sec := secC) hH hp (momentum_circle hΔ hl hT hI) (fun y x => KiC_odd (Real.arcosh Δ) y x) Axis.UCirc_even
    (fun x u => VC_even c1 x u) secC_qmp secC_coe (h3.mono fun p h4 h0 hy n hn => ((h4 h0 hy n (by omega)).2.2 hn).1.exists)⟩

/-- **(5.6) for the finite chains, Δ > 1** (10_axisroots.tex:32-40): for every weak limit μ, at almost every (x,y), 0 < y < t: if
E_{n₀}(y) ≠ 0, y_{n₀} = y and y_{n+1} = t - y_n, then V(nt+y_n) - V(nt-y_n) = I_{n+1}(x,y_n) + G_n(y_n) for all n ≥ n₀ + 2. -/
theorem wrong_easyAxis (hν' : ν < 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))), ∀ n₀ : ℕ, 1 ≤ n₀ →
          (circHeights Δ hΔ).E (VC μ) I n₀ p.1 p.2 ≠ 0 → ∀ n : ℕ, n₀ + 2 ≤ n →
          let y := (circHeights Δ hΔ).alt n₀ n p.2
          VC μ p.1 (n*Real.arcosh Δ + y) - VC μ p.1 (n*Real.arcosh Δ - y) = I (n+1) p.1 y + (circHeights Δ hΔ).G I n p.1 y := by
  obtain ⟨hH, hp⟩ := holes_circ hΔ hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := propagate_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz hν'
  exact ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ =>
    wrong_ae (circHeights Δ hΔ) hH hp (momentum_circle hΔ hl hT hI) (h2 χ μ hχ hμ).2.2⟩

/-- **E_n = 0 for the finite chains, Δ > 1** (10_axisroots.tex:79-86, 139-141), 0 < ν ≤ 1/2: for every weak limit μ, at almost
every (x,y), 0 < y < t, for all n ≥ 1: E_n(y) = 0, that is I_{n+1}(x,y) = V(x+i(nt+y)) - V(x+i(nt-y)). -/
theorem zero_easyAxis (hν' : ν ≤ 1/2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ (χ : ℕ → ℕ) (μ : Measure Cyl) [IsFiniteMeasure μ], StrictMono χ →
        Tendsto (fun k => sph (rootM ((ends per a g).r * φ (ψ (χ k))) (cyl ∘ r (φ (ψ (χ k))) (ω (χ k))))) atTop (𝓝 (sph μ)) →
        ∀ᵐ p ∂((volume : Measure Circ).prod (volume.restrict (Ioo (0:ℝ) (Real.arcosh Δ)))), ∀ n : ℕ, 1 ≤ n →
          (circHeights Δ hΔ).E (VC μ) I n p.1 p.2 = 0 := by
  obtain ⟨hH, hp⟩ := holes_circ hΔ hl hT b z
  obtain ⟨ψ, hψ, h1⟩ := propagate_easyAxis hΔ hl hT hI hF hr hn hφ hm hν hz (by linarith)
  refine ⟨ψ, hψ, h1.mono fun ω h2 χ μ _ hχ hμ => ?_⟩
  obtain ⟨c1, c2, h3⟩ := h2 χ μ hχ hμ
  filter_upwards [h3, Axis.ae_reflect h3, Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (Real.arcosh Δ)) measurableSet_Ioo)] with p a1 a2 a3 n h4
  exact Axis.circ_E_zero hΔ (c2.trans_le hν') hH hp (lemma_4_2_easyAxis hΔ (hl z b) (hT z b)) (momentum_circle hΔ hl hT hI)
    a3.1 a3.2 a1 a2 h4
end EasyAxis

#print axioms odd_isotropic
#print axioms interior_isotropic
#print axioms exists_weak_isotropic
#print axioms exponents_isotropic
#print axioms propagate_isotropic
#print axioms wrong_isotropic
#print axioms zero_isotropic
#print axioms odd_easyAxis
#print axioms interior_easyAxis
#print axioms exists_weak_easyAxis
#print axioms exponents_easyAxis
#print axioms propagate_easyAxis
#print axioms wrong_easyAxis
#print axioms zero_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
