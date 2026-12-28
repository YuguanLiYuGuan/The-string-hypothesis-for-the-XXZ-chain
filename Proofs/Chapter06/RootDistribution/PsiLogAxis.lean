import Original56.TieAxis
import Bridge.StepsAxisSeg
import Bridge.StepsSeq

/-!
The exponent of Ψ_U is a difference of two edge potentials (13b_precision.tex:136-142), Δ ≥ 1, t = 1 for Δ = 1, t = arcosh Δ for
Δ > 1.  Here u = j, v = 1, t' = jt, and Ψ_U is formed with the sums (2.8) of the chain at w = x + i(y - (j+2)t).

* `psiA_at`: at one point, along a sequence of samples with (3.15): (rL)⁻¹ log|Ψ_U| tends to the end weights plus I_j + I_{j+2}.
* `logpsi_isotropic`, `logpsi_easyAxis`: along almost every sequence of samples, at almost every (x,y), |y| < t, for all j ≥ 1:
  Ψ_U ≠ 0 for large L and (rL)⁻¹ log|Ψ_U| → 𝓛_{-t'+y}(x) - 𝓛_{t'+y}(x) (the predicate `Lm`), where
  𝓛_b(x) = log|φ(x+ib)| - V(x+i(b-t)) - V(x+i(b+t)) and V is the potential of
  the measure (1.6), for ν ≤ 1/2 the only weak limit of the root measures (`Chain.law_isotropic`, `Chain.law_easyAxis`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Bridge Bridge.Steps
open Lim Seg Plane Ang Inv
open Har (PsiO)
open Axis (Cyl lineHeights circHeights DataLine DataCirc VL VC psA edgeLine edgeCirc)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)
open Gibbs.Bond (pressure)
open scoped LogQuad

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {M : TBA.Model X μ} {Γ : Axis.Chars X μ} (h : Axis.Heights M Γ)

/-- **The exponent of Ψ_U at one point, Δ ≥ 1**: the two end weights and I_j + I_{j+2}. -/
theorem psiA_at {N : ℕ → ℝ} {e q : ℕ → ℕ → ℂ} {I : ℕ → X → ℝ → ℝ} {x : X} {y : ℝ} (hev : ∀ x u, h.U x (-u) = h.U x u) (j : ℕ)
    (he : ∀ l : ℕ, Lm N (fun k => e k l) (h.U x (y - (j+2)*h.t + 2*l*h.t))) (hq : ∀ k l, q k l ≠ 0)
    (h1 : Lm N (fun k => Fu (e k) (q k) 1 (j+1)) (h.U x (y - j*h.t) + I j x y))
    (h2 : Lm N (fun k => Fu (e k) (q k) 0 (j+2*1)) (h.U x (y - (j+2)*h.t) + I (j+2) x y)) :
    Lm N (fun k => Fu (e k) (q k) 1 (j+1) * Fu (e k) (q k) 0 (j+2*1) * Fu (e k) (q k) (j+1+1) (j+2*1+1) /
      (e k (j+1) * e k (j+2*1) * Fu (e k) (q k) 0 1)) (psA h I j x y) := by
  have a : ∀ i : ℕ, Lm N (fun k => Fu (e k) (q k) i (i+1)) (h.U x (y - (j+2)*h.t + 2*i*h.t)) := fun i =>
    (he i).congr (Eventually.of_forall fun k => (Fu_succ (hq k) i).symm)
  have b := ((h1.mul h2).mul (a (j+2*1))).div (((he (j+1)).mul (he (j+2*1))).mul (a 0))
  have e1 : psA h I j x y = h.U x (y - j*h.t) + I j x y + (h.U x (y - (j+2)*h.t) + I (j+2) x y) +
      h.U x (y - (j+2)*h.t + 2*((j+2*1 : ℕ):ℝ)*h.t) - (h.U x (y - (j+2)*h.t + 2*((j+1 : ℕ):ℝ)*h.t) +
        h.U x (y - (j+2)*h.t + 2*((j+2*1 : ℕ):ℝ)*h.t) + h.U x (y - (j+2)*h.t + 2*((0 : ℕ):ℝ)*h.t)) := by
    unfold psA
    rw [← hev x (j * h.t - y), show -(j * h.t - y) = y - j * h.t by ring,
      show y - (j+2)*h.t + 2*((j+1 : ℕ):ℝ)*h.t = j * h.t + y by push_cast; ring,
      show y - (j+2)*h.t + 2*((0 : ℕ):ℝ)*h.t = y - (j+2)*h.t by push_cast; ring]
    ring
  rw [e1]
  exact b
end General

/-! ### The chains -/

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]

set_option quotPrecheck false in
local notation "𝐍[" L "]" => (((ends per a g).r * L : ℕ) : ℝ)

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
include hl hT hF hr hm hν hν' hn hz

/-- **(rL)⁻¹ log|Ψ_U| → 𝓛_{-j+y} - 𝓛_{j+y}** (13b_precision.tex:136-142) at Δ = 1, Ψ_U at w = x + i(y - (j+2)), for every j ≥ 1:
along almost every sequence of samples and for almost every (x,y), |y| < 1. -/
theorem logpsi_isotropic {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD 1 per a g V b (φ (ψ k)), ∀ᵐ p : ℝ × ℝ, |p.2| < 1 → ∀ j : ℕ, 1 ≤ j →
      Lm (fun k => 𝐍[φ (ψ k)]) (fun k => PsiO ((ends per a g).h id (fun _ => 1) Complex.I (φ (ψ k)))
          (fusedT (ends per a g) id (fun _ => 1) 1 (φ (ψ k)) (f (φ (ψ k)) (ω k))) j 1
          ((p.1 : ℂ) + (p.2 - (j+2) : ℝ) * Complex.I))
        (edgeLine (VL (Axis.target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
            fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))) p.1 (-j + p.2) -
          edgeLine (VL (Axis.target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
            fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))) p.1 (j + p.2)) := by
  have D := tieData_line (hl z b) (hT z b) rfl
  have hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) (lineHeights.IM (holes (l z b) (T z b))) :=
    (Axis.dataLine_iff fun n => (Axis.line_holes (hl z b) (hT z b) n).2).2 (lineHeights.IM_momentum D.bm)
  obtain ⟨ψ, hψ, h1⟩ := seq_isotropic hF hr hm hl hT hν hν' hn hz hI hφ
  refine ⟨ψ, hψ, h1.mono fun ω h2 => ?_⟩
  have e0 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  have e1 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ l : ℕ,
      (∀ L, (ends per a g).h id (fun _ => 1) Complex.I L l (wL p) ≠ 0) ∧
      Tendsto (fun L => lg 𝐍[L] ((ends per a g).h id (fun _ => 1) Complex.I L l (wL p))) atTop
        (𝓝 (lineHeights.U p.1 (p.2 + 2*l*lineHeights.t))) := ae_all_iff.2 fun l =>
    Steps.edge_axis lineHeights (mX := volume) (pr := id) (η := Complex.I) Measure.AbsolutelyContinuous.rfl differentiable_id
      (differentiable_const _) rfl one_ne_zero ⟨1, one_ne_zero⟩ (fun w l => Har.id_edge w l) (ends per a g) l
  have e2 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ k, Qline (r (φ (ψ k)) (ω k)) (wL p) ≠ 0 :=
    ae_all_iff.2 fun k => (ae_not_root (mX := volume) fun i => (r (φ (ψ k)) (ω k) i).elim 0 Complex.im).mono fun p hp =>
      (Qline_lg 1 (r (φ (ψ k)) (ω k)) fun i h1 => hp i (by rw [h1]; simp [wL])).1
  have e3 := ae_all_iff.2 fun j : ℕ => Lim.ae_shift e1 (-((j:ℝ)+2))
  have e4 := ae_all_iff.2 fun j : ℕ => ae_all_iff.2 fun l : ℕ => Lim.ae_shift e2 (-((j:ℝ)+2) + (2*(l:ℝ) - 1))
  rw [← Measure.volume_eq_prod] at e3 e4
  filter_upwards [h2, e0, e3, e4] with p a1 a2 a3 a4 hy j hj
  have hφ' := (hφ.comp hψ).tendsto_atTop
  have ew : (p.1 : ℂ) + (p.2 - (j+2) : ℝ) * Complex.I = wL (p.1, p.2 + -((j:ℝ)+2)) := rfl
  have hq : ∀ k l : ℕ, Qline (r (φ (ψ k)) (ω k)) (wL (p.1, p.2 + -((j:ℝ)+2)) + ((2*(l:ℝ) - 1) * 1 : ℝ) * Complex.I) ≠ 0 :=
    fun k l => by
    have c := a4 j l k
    rwa [show wL (p.1, p.2 + (-((j:ℝ)+2) + (2*(l:ℝ) - 1))) =
      wL (p.1, p.2 + -((j:ℝ)+2)) + ((2*(l:ℝ) - 1) * 1 : ℝ) * Complex.I by unfold wL; push_cast; ring] at c
  have b1 := a1 1 (j+1) (by omega) hy
  have b2 := a1 0 (j+2*1) (by omega) hy
  have key := psiA_at lineHeights (N := fun k => 𝐍[φ (ψ k)]) (x := p.1) (y := p.2) (I := lineHeights.IM (holes (l z b) (T z b)))
    D.even j (e := fun k l => (ends per a g).h id (fun _ => 1) Complex.I (φ (ψ k)) l (wL (p.1, p.2 + -((j:ℝ)+2))))
    (q := fun k l => Qline (r (φ (ψ k)) (ω k)) (wL (p.1, p.2 + -((j:ℝ)+2)) + ((2*(l:ℝ) - 1) * 1 : ℝ) * Complex.I))
    (fun l => by
      have c := a3 j l
      refine ⟨Eventually.of_forall fun k => c.1 _, ?_⟩
      have c2 := c.2.comp hφ'
      rwa [show lineHeights.t = 1 from rfl, show p.2 + -((j:ℝ)+2) + 2*(l:ℝ)*1 = p.2 - ((j:ℝ)+2)*1 + 2*(l:ℝ)*1 by ring] at c2)
    hq
    (by
      rw [show p.2 - ((1:ℕ) + ((j+1:ℕ):ℝ))*1 = p.2 + -((j:ℝ)+2) by push_cast; ring,
        show p.2 + (((1:ℕ):ℝ) - ((j+1:ℕ):ℝ))*1 = p.2 - (j:ℝ)*1 by push_cast; ring, show j+1-1 = j by omega] at b1
      exact b1)
    (by
      rw [show p.2 - ((0:ℕ) + ((j+2*1:ℕ):ℝ))*1 = p.2 + -((j:ℝ)+2) by push_cast; ring,
        show p.2 + (((0:ℕ):ℝ) - ((j+2*1:ℕ):ℝ))*1 = p.2 - ((j:ℝ)+2)*1 by push_cast; ring, show j+2*1-0 = j+2 by omega] at b2
      exact b2)
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hP := psA_eq D.pot D.bm D.even n p.1 (y := p.2) hy
  rw [show lineHeights.t = 1 from rfl, mul_one] at hP
  have hP' := hP.symm
  rw [hP'] at key
  refine key.congr (Eventually.of_forall fun k => ?_)
  have hE := fun (i i' : ℕ) (hi : i < i') => (hol_isotropic hF hr (φ (ψ k)) (ω k)).eq i i' hi
    (wL (p.1, p.2 + -(((n+1:ℕ):ℝ)+2))) (by simpa [wL] using a2) (hq k)
  unfold PsiO
  rw [ew, hE _ _ (show 1 < n+1+1 by omega), hE _ _ (show 0 < n+1+2*1 by omega), hE _ _ (show n+1+1+1 < n+1+2*1+1 by omega),
    hE _ _ (show 0 < 1 by omega)]
  rfl
end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
include hΔ hl hT hF hr hm hν hν' hn hz

/-- **(rL)⁻¹ log|Ψ_U| → 𝓛_{-jt+y} - 𝓛_{jt+y}** (13b_precision.tex:136-142) at Δ > 1, t = arcosh Δ, Ψ_U at w = x + i(y - (j+2)t),
for every j ≥ 1: along almost every sequence of samples and for almost every (x,y), 0 < x ≤ 2π, |y| < t. -/
theorem logpsi_easyAxis {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ ω ∂Measure.infinitePi fun k => gibbsD Δ per a g V b (φ (ψ k)),
    ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)), |p.2| < Real.arcosh Δ → ∀ j : ℕ, 1 ≤ j →
      Lm (fun k => 𝐍[φ (ψ k)])
        (fun k => PsiO ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (φ (ψ k)))
          (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) (φ (ψ k)) (f (φ (ψ k)) (ω k))) j 1
          ((p.1 : ℂ) + (p.2 - (j+2)*Real.arcosh Δ : ℝ) * Complex.I))
        (edgeCirc (Real.arcosh Δ) (VC (Axis.target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
            fun x v => (Sum.inl (x, v) : Cyl))) p.1 (-(j*Real.arcosh Δ) + p.2) -
          edgeCirc (Real.arcosh Δ) (VC (Axis.target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
            fun x v => (Sum.inl (x, v) : Cyl))) p.1 (j*Real.arcosh Δ + p.2)) := by
  have D := tieData_circ hΔ (hl z b) (hT z b) rfl rfl
  have hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b)))
      ((circHeights Δ hΔ).IM (holes (l z b) (T z b))) :=
    (Axis.dataCirc_iff hΔ (Axis.circ_holes hΔ (hl z b) (hT z b))).2 ((circHeights Δ hΔ).IM_momentum D.bm)
  obtain ⟨ψ, hψ, h1⟩ := seq_easyAxis hF hr hΔ hm hl hT hν hν' hn hz hI hφ
  refine ⟨ψ, hψ, h1.mono fun ω h2 => ?_⟩
  set t := Real.arcosh Δ with ht
  set mX : Measure ℝ := volume.restrict (Ioc (0:ℝ) (2*π)) with hmX
  have e0 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), Real.sin p.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 sin_null)
  have e1 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), ∀ l : ℕ,
      (∀ L, (ends per a g).h Complex.sin Complex.cos (t * Complex.I) L l (wL p) ≠ 0) ∧
      Tendsto (fun L => lg 𝐍[L] ((ends per a g).h Complex.sin Complex.cos (t * Complex.I) L l (wL p))) atTop
        (𝓝 ((circHeights Δ hΔ).U (p.1 : Circ) (p.2 + 2*l*(circHeights Δ hΔ).t))) := ae_all_iff.2 fun l =>
    Steps.edge_axis (circHeights Δ hΔ) (mX := mX) (pr := fun x : ℝ => (x : Circ)) (η := t * Complex.I)
      Measure.restrict_le_self.absolutelyContinuous Complex.differentiable_sin Complex.differentiable_cos Complex.sin_zero
      (by simp) ⟨π/2, by simp⟩ (fun w l => Har.sin_edge t w l) (ends per a g) l
  have e2 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), ∀ k, Qcirc (r (φ (ψ k)) (ω k)) (wL p) ≠ 0 :=
    ae_all_iff.2 fun k => (ae_not_root (mX := mX) fun i => Sum.elim Complex.im (fun _ => (0:ℝ)) (r (φ (ψ k)) (ω k) i)).mono
      fun p hp => (Qcirc_lg 1 (r (φ (ψ k)) (ω k)) (meas_kerCyl _ _) fun i => by
        have h1 := hp i
        generalize r (φ (ψ k)) (ω k) i = s at h1
        rcases s with w' | b
        · exact h1
        · simp).1
  have e3 := ae_all_iff.2 fun j : ℕ => Lim.ae_shift e1 (-(((j:ℝ)+2)*t))
  have e4 := ae_all_iff.2 fun j : ℕ => ae_all_iff.2 fun l : ℕ => Lim.ae_shift e2 (-(((j:ℝ)+2)*t) + (2*(l:ℝ) - 1)*t)
  filter_upwards [h2, e0, e3, e4] with p a1 a2 a3 a4 hy j hj
  have hφ' := (hφ.comp hψ).tendsto_atTop
  have ew : (p.1 : ℂ) + (p.2 - (j+2)*t : ℝ) * Complex.I = wL (p.1, p.2 + -(((j:ℝ)+2)*t)) := rfl
  have hq : ∀ k l : ℕ, Qcirc (r (φ (ψ k)) (ω k)) (wL (p.1, p.2 + -(((j:ℝ)+2)*t)) + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) ≠ 0 :=
    fun k l => by
    have c := a4 j l k
    rwa [show wL (p.1, p.2 + (-(((j:ℝ)+2)*t) + (2*(l:ℝ) - 1)*t)) =
      wL (p.1, p.2 + -(((j:ℝ)+2)*t)) + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I by unfold wL; push_cast; ring] at c
  have b1 := a1 1 (j+1) (by omega) hy
  have b2 := a1 0 (j+2*1) (by omega) hy
  have key := psiA_at (circHeights Δ hΔ) (N := fun k => 𝐍[φ (ψ k)]) (x := (p.1 : Circ)) (y := p.2)
    (I := (circHeights Δ hΔ).IM (holes (l z b) (T z b))) D.even j
    (e := fun k l => (ends per a g).h Complex.sin Complex.cos (t * Complex.I) (φ (ψ k)) l (wL (p.1, p.2 + -(((j:ℝ)+2)*t))))
    (q := fun k l => Qcirc (r (φ (ψ k)) (ω k)) (wL (p.1, p.2 + -(((j:ℝ)+2)*t)) + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I))
    (fun l => by
      have c := a3 j l
      exact ⟨Eventually.of_forall fun k => c.1 _, c.2.comp hφ'⟩)
    hq
    (by
      rw [show p.2 - ((1:ℕ) + ((j+1:ℕ):ℝ))*t = p.2 + -(((j:ℝ)+2)*t) by push_cast; ring,
        show p.2 + (((1:ℕ):ℝ) - ((j+1:ℕ):ℝ))*t = p.2 - (j:ℝ)*t by push_cast; ring, show j+1-1 = j by omega] at b1
      exact b1)
    (by
      rw [show p.2 - ((0:ℕ) + ((j+2*1:ℕ):ℝ))*t = p.2 + -(((j:ℝ)+2)*t) by push_cast; ring,
        show p.2 + (((0:ℕ):ℝ) - ((j+2*1:ℕ):ℝ))*t = p.2 - ((j:ℝ)+2)*t by push_cast; ring, show j+2*1-0 = j+2 by omega] at b2
      exact b2)
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hP' := (psA_eq D.pot D.bm D.even n (p.1 : Circ) (y := p.2) hy).symm
  rw [hP'] at key
  refine key.congr (Eventually.of_forall fun k => ?_)
  have hE := fun (i i' : ℕ) (hi : i < i') => (hol_easyAxis hF hr (φ (ψ k)) (ω k)).eq i i' hi
    (wL (p.1, p.2 + -((((n+1:ℕ):ℝ)+2)*t))) (by simpa [wL] using a2) (hq k)
  unfold PsiO
  rw [ew, hE _ _ (show 1 < n+1+1 by omega), hE _ _ (show 0 < n+1+2*1 by omega), hE _ _ (show n+1+1+1 < n+1+2*1+1 by omega),
    hE _ _ (show 0 < 1 by omega)]
  rfl
end EasyAxis

#print axioms psiA_at
#print axioms logpsi_isotropic
#print axioms logpsi_easyAxis

end XXZ.AnnalsGibbs.TBA.Original
