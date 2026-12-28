import Bridge.StepsSplitAxis
import AnnalsGibbs.ClaudeTBAGapC27

/-!
(3.15) for the finite chains (04_inversion.tex:356-361): both lines at the same w in measure for Δ ≥ 1, and the limits along
almost every sample sequence (09_segments.tex:32-45) for 0 ≤ Δ < 1, Δ = 1 and Δ > 1.

The samples of the length L are the joint eigenvectors i of the sector N = m_L with the Gibbs law e^{-bE}, r L i are the roots of
the Q-functions with the losses of degree, and F_ij = `fused` is given by the sums (2.8) with these roots.

* `lim_two_isotropic`, `lim_two_easyAxis`: log|A|/(rL) → H_0 + I_D and log|B|/(rL) → H_D - I_D for A = F_{0D}, B = F_{1,D+1} at
  the same w = x + iy - Dη, |y| < t, in measure for the product of the law and area on compact sets.  For Δ < 1 this is
  `lim_plane`.
* `seq_*`: every subsequence φ has a further one ψ such that for almost every sequence of samples i_k in the product of the sample
  spaces of the lengths φ(ψ(k)), at almost every observation point x + iy, log|F|/(rL) converges to the limit of (3.15): both
  lines for all rows (0 ≤ Δ < 1), the first line for every F_ij, i < j, in the strip about its own midline (Δ ≥ 1).

There is no premise on the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)

/-! ### Both lines at the same point for Δ ≥ 1 -/

section General
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  [∀ L, IsProbabilityMeasure (P L)] {t : ℝ} {E : Set ℝ} {mX : Measure ℝ} [SFinite mX]
  [IsFiniteMeasureOnCompacts (mX.prod (volume : Measure ℝ))] {Q : ∀ L, Ω L → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  {H : ℕ → ℕ → ℂ → ℂ} {N : ℕ → ℝ} {D : ℕ} {U₀ U₁ : ℂ → ℝ}

/-- From uniform convergence in probability on the compact sets without the excluded lines to convergence in measure on all
compact sets of the strip, for the fused sums with the roots: both lines of (3.15) at the same w. -/
theorem two_lines (hE : IsClosed E) (hE0 : mX E = 0) (hQ : ∀ L ω, {v | Q L ω v = 0}.Countable)
    (hF : ∀ L ω, HolExt (H L) (Q L ω) t E (F L ω)) (hD : 0 < D)
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ offLines t E → ∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K,
      (F L ω 0 D (shiftD t 0 D ζ) ≠ 0 ∧ |lg (N L) (F L ω 0 D (shiftD t 0 D ζ)) - U₀ ζ| < δ) ∧
      F L ω 1 (D+1) (shiftD t 0 D ζ) ≠ 0 ∧ |lg (N L) (F L ω 1 (D+1) (shiftD t 0 D ζ)) - U₁ ζ| < δ}) atTop (𝓝 0))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKt : ∀ p ∈ K, |p.2| < t) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => ∫⁻ ω, (mX.prod volume) {p : ℝ × ℝ | p ∈ K ∧ ¬ (
      (fused (H L) (Q L ω) t 0 D (shiftD t 0 D (wL p)) ≠ 0 ∧
        |lg (N L) (fused (H L) (Q L ω) t 0 D (shiftD t 0 D (wL p))) - U₀ (wL p)| < δ) ∧
      fused (H L) (Q L ω) t 1 (D+1) (shiftD t 0 D (wL p)) ≠ 0 ∧
        |lg (N L) (fused (H L) (Q L ω) t 1 (D+1) (shiftD t 0 D (wL p))) - U₁ (wL p)| < δ)} ∂P L) atTop (𝓝 0) := by
  let V : Set (ℝ × ℝ) := {p | |p.2| < t ∧ p.1 ∉ E}
  have hVo : IsOpen V := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    (hE.isOpen_compl.preimage continuous_fst)
  have hKV : (mX.prod volume) (K \ V) = 0 := by
    refine measure_mono_null (t := E ×ˢ univ) (fun p hp => ⟨?_, mem_univ _⟩) ?_
    · by_contra h3; exact hp.2 ⟨hKt p hp.1, h3⟩
    · rw [Measure.prod_prod, hE0, zero_mul]
  have hwc : Continuous wL := by unfold wL; fun_prop
  have r1 : ∀ p : ℝ × ℝ, (wL p).re = p.1 := fun p => by simp [wL]
  have r2 : ∀ p : ℝ × ℝ, (wL p).im = p.2 := fun p => by simp [wL]
  have Winj : Function.Injective fun p : ℝ × ℝ => shiftD t 0 D (wL p) := fun p q' hpq => by
    have a1 := congrArg Complex.re hpq
    have a2 := congrArg Complex.im hpq
    beta_reduce at a1 a2
    rw [shiftD_re, shiftD_re, r1, r1] at a1
    rw [shiftD_im, shiftD_im, r2, r2] at a2
    exact Prod.ext a1 (by linarith)
  refine area_small hVo.measurableSet hK hKV
    (S' := fun L ω => {p | ¬ ((F L ω 0 D (shiftD t 0 D (wL p)) ≠ 0 ∧
        |lg (N L) (F L ω 0 D (shiftD t 0 D (wL p))) - U₀ (wL p)| < δ) ∧
      F L ω 1 (D+1) (shiftD t 0 D (wL p)) ≠ 0 ∧ |lg (N L) (F L ω 1 (D+1) (shiftD t 0 D (wL p))) - U₁ (wL p)| < δ)})
    (fun L ω => ?_) fun K' hK' hKV' => ?_
  · have a1 := ((countable_verts (hQ L ω) t).preimage Winj).measure_zero (mX.prod (volume : Measure ℝ))
    have a2 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), p ∉ K \ V := measure_eq_zero_iff_ae_notMem.1 hKV
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 a1, a2] with p hp hp2 hp3
    refine ⟨hp3.1, ?_⟩
    have hpV : p ∈ V := by by_contra h6; exact hp2 ⟨hp3.1, h6⟩
    have hre : (shiftD t 0 D (wL p)).re ∉ E := by rw [shiftD_re, r1]; exact hpV.2
    have e1 := (hF L ω).eq 0 D hD _ hre (not_not.1 hp)
    have e2 := (hF L ω).eq 1 (D + 1) (by omega) _ hre (not_not.1 hp)
    have h7 := hp3.2
    change ¬ _
    rw [e1, e2]
    exact h7
  · have a1 := h (wL '' K') (hK'.image hwc) (by
      rintro _ ⟨p, hp, rfl⟩
      have h3 := (hKV' hp).2
      exact ⟨by simpa [r2] using h3.1, by simpa [r1] using h3.2⟩) δ hδ
    refine prob_mono a1 (Eventually.of_forall fun L ω hω h3 => ?_)
    obtain ⟨p, hp, h4⟩ := hω
    exact h4 (h3 (wL p) (mem_image_of_mem _ hp))
end General

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]

/-- **Both lines of (3.15) in measure** at Δ = 1, at the same w = x + iy - iD, |y| < 1, for all D ≥ 2. -/
theorem lim_two_isotropic {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
    (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
    (hm : ∀ L, m L ≤ L) {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I) {D : ℕ} (hD : 2 ≤ D) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKt : ∀ p ∈ K, |p.2| < 1) {δ : ℝ} (hδ : 0 < δ) :
    let w := fun p : ℝ × ℝ => shiftD 1 0 D (wL p)
    let A := fun L i p => fused ((ends per a g).h id (fun _ => 1) Complex.I L) (Qline (r L i)) 1 0 D (w p)
    let B := fun L i p => fused ((ends per a g).h id (fun _ => 1) Complex.I L) (Qline (r L i)) 1 1 (D+1) (w p)
    Tendsto (fun L => ∫⁻ i, (volume.prod volume) {p : ℝ × ℝ | p ∈ K ∧ ¬ (
      (A L i p ≠ 0 ∧ |lg (((ends per a g).r * L : ℕ) : ℝ) (A L i p) - (Real.log ‖w p / 2‖ + I D (wL p).re (wL p).im)| < δ) ∧
      B L i p ≠ 0 ∧ |lg (((ends per a g).r * L : ℕ) : ℝ) (B L i p) -
        (Real.log ‖w p / 2 + D * Complex.I‖ - I D (wL p).re (wL p).im)| < δ)} ∂gibbsD 1 per a g V b L) atTop (𝓝 0) :=
  two_lines (U₀ := fun ζ => Real.log ‖shiftD 1 0 D ζ / 2‖ + I D ζ.re ζ.im)
    (U₁ := fun ζ => Real.log ‖shiftD 1 0 D ζ / 2 + D * Complex.I‖ - I D ζ.re ζ.im) isClosed_singleton (measure_singleton _)
    (fun L i => (geo_line (conj_isotropic hF hr L i)).zeros) (hol_isotropic hF hr) (by omega)
    (fun K' h1 h2 δ' h3 => pot_isotropic hF hm hl hT hν hν' hn hz hD hI h1 h2 h3) hK hKt hδ

/-- **Both lines of (3.15) in measure** for Δ > 1, at the same w = x + iy - iDt, t = arcosh Δ, 0 < x ≤ 2π, |y| < t, for all
D ≥ 2. -/
theorem lim_two_easyAxis {Δ : ℝ} {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
    (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
    (hΔ : 1 < Δ) (hm : ∀ L, m L ≤ L) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I) {D : ℕ} (hD : 2 ≤ D)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKt : ∀ p ∈ K, |p.2| < Real.arcosh Δ) {δ : ℝ} (hδ : 0 < δ) :
    let w := fun p : ℝ × ℝ => shiftD (Real.arcosh Δ) 0 D (wL p)
    let A := fun L i p => fused ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L i))
      (Real.arcosh Δ) 0 D (w p)
    let B := fun L i p => fused ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L i))
      (Real.arcosh Δ) 1 (D+1) (w p)
    Tendsto (fun L => ∫⁻ i, ((volume.restrict (Ioc 0 (2*π))).prod volume) {p : ℝ × ℝ | p ∈ K ∧ ¬ (
      (A L i p ≠ 0 ∧ |lg (((ends per a g).r * L : ℕ) : ℝ) (A L i p) -
        (Real.log ‖Complex.sin (w p / 2)‖ + I D ((wL p).re : Circ) (wL p).im)| < δ) ∧
      B L i p ≠ 0 ∧ |lg (((ends per a g).r * L : ℕ) : ℝ) (B L i p) -
        (Real.log ‖Complex.sin (w p / 2 + D * (Real.arcosh Δ * Complex.I))‖ - I D ((wL p).re : Circ) (wL p).im)| < δ)}
      ∂gibbsD Δ per a g V b L) atTop (𝓝 0) :=
  two_lines (U₀ := fun ζ => Real.log ‖Complex.sin (shiftD (Real.arcosh Δ) 0 D ζ / 2)‖ + I D (ζ.re : Circ) ζ.im)
    (U₁ := fun ζ => Real.log ‖Complex.sin (shiftD (Real.arcosh Δ) 0 D ζ / 2 + D * (Real.arcosh Δ * Complex.I))‖ -
      I D (ζ.re : Circ) ζ.im) (isClosed_eq Real.continuous_sin continuous_const) sin_null
    (fun L i => (geo_circ (Real.arcosh Δ) (conj_easyAxis hF hr L i)).zeros) (hol_easyAxis hF hr) (by omega)
    (fun K' h1 h2 δ' h3 => pot_easyAxis hF hΔ hm hl hT hν hν' hn hz hD hI h1 h2 h3) hK hKt hδ

/-! ### Almost every sample sequence -/

/-- **(3.15) along almost every sample sequence**, 0 ≤ Δ < 1: for every row j ≤ `len α` and almost every x + iy with |y| < πc_j,
log|F_{0D}(w)|/(rL) → log|sinh(w/2)| + I_D and log|F_{1,D+1}(w)|/(rL) → log|sinh(w/2+Dη)| - I_D, w = x + iy + iφ_D - Dη. -/
theorem seq_plane {α : ℝ} {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
    (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
    (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I j)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂Measure.infinitePi fun k => gibbs per (π*α) a g V b (φ (ψ k)),
      ∀ᵐ p : ℝ × ℝ, ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → |p.2| < π * (row α j).c →
        let F := fun k => fused ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (φ (ψ k)))
          (Qplane (r (φ (ψ k)) (ω k))) (π*α)
        ((∀ᶠ k in atTop, F k 0 ((row α j).u + (row α j).v) (wP α j p) ≠ 0) ∧
          Tendsto (fun k => lg (((ends per a g).r * φ (ψ k) : ℕ) : ℝ) (F k 0 ((row α j).u + (row α j).v) (wP α j p))) atTop
            (𝓝 (edgeH α 0 (wP α j p) + I j p.1 p.2))) ∧
        ((∀ᶠ k in atTop, F k 1 ((row α j).u + (row α j).v + 1) (wP α j p) ≠ 0) ∧
          Tendsto (fun k => lg (((ends per a g).r * φ (ψ k) : ℕ) : ℝ) (F k 1 ((row α j).u + (row α j).v + 1) (wP α j p))) atTop
            (𝓝 (edgeH α ((row α j).u + (row α j).v) (wP α j p) - I j p.1 p.2))) :=
  limits_product _ (isLen_len h0 h1) (lim_plane hF hr h0 h1 hm hν hν' hn hz hI) hφ

/-- **(3.15), first line, along almost every sample sequence**, Δ = 1: for all i < j and almost every x + iy with |y| < 1,
log|F_ij(x+iy-i(i+j))|/(rL) → log|(x+iy)/2 + i(i-j)/2| + I_{j-i}(x,y). -/
theorem seq_isotropic {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
    (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
    (hm : ∀ L, m L ≤ L) {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)),
      ∀ᵐ p : ℝ × ℝ, ∀ i j : ℕ, i < j → |p.2| < 1 →
        let F := fun k => fused ((ends per a g).h id (fun _ => 1) Complex.I (φ (ψ k))) (Qline (r (φ (ψ k)) (ω k))) 1
        (∀ᶠ k in atTop, F k i j (wL (p.1, p.2 - (i+j)*1)) ≠ 0) ∧
        Tendsto (fun k => lg (((ends per a g).r * φ (ψ k) : ℕ) : ℝ) (F k i j (wL (p.1, p.2 - (i+j)*1)))) atTop
          (𝓝 (Real.log ‖((p.1:ℂ) + (p.2 + ((i:ℝ) - j)*1 : ℝ) * Complex.I) / 2‖ + I (j-i) p.1 p.2)) :=
  axis_limits_product lineHeights _ (lim_isotropic hF hr hm hl hT hν hν' hn hz hI) hφ

/-- **(3.15), first line, along almost every sample sequence**, Δ > 1, t = arcosh Δ: for all i < j and almost every x + iy,
0 < x ≤ 2π, |y| < t, log|F_ij(x+iy-i(i+j)t)|/(rL) → log|sin((x+iy)/2 + i(i-j)t/2)| + I_{j-i}(x,y). -/
theorem seq_easyAxis {Δ : ℝ} {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
    (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
    (hΔ : 1 < Δ) (hm : ∀ L, m L ≤ L) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
      ∀ᵐ p ∂((volume.restrict (Ioc 0 (2*π))).prod volume), ∀ i j : ℕ, i < j → |p.2| < Real.arcosh Δ →
        let F := fun k => fused ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (φ (ψ k)))
          (Qcirc (r (φ (ψ k)) (ω k))) (Real.arcosh Δ)
        (∀ᶠ k in atTop, F k i j (wL (p.1, p.2 - (i+j)*Real.arcosh Δ)) ≠ 0) ∧
        Tendsto (fun k => lg (((ends per a g).r * φ (ψ k) : ℕ) : ℝ) (F k i j (wL (p.1, p.2 - (i+j)*Real.arcosh Δ)))) atTop
          (𝓝 (Real.log ‖Complex.sin (((p.1:ℂ) + (p.2 + ((i:ℝ) - j)*Real.arcosh Δ : ℝ) * Complex.I) / 2)‖ +
            I (j-i) (p.1 : Circ) p.2)) :=
  axis_limits_product (circHeights Δ hΔ) _ (lim_easyAxis hF hr hΔ hm hl hT hν hν' hn hz hI) hφ

#print axioms lim_two_isotropic
#print axioms lim_two_easyAxis
#print axioms seq_plane
#print axioms seq_isotropic
#print axioms seq_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
