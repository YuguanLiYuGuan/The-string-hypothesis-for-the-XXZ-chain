import AFOSixAxis
import Original56.LawProb
import Bridge.StepsBase
import AnnalsGibbs.ClaudeTBATruncM

/-! Section 6.3. Adapted from Bridge.StepsContourAxis. Here the weak
convergence used for removing the truncation is passed explicitly, then
proved with Original.prob_isotropic and Original.prob_easyAxis. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Trunc.AF
open Seg Lim Axis Raw Ang Plane Smooth
open Har (mult Rect)
open Inv (HolExt CRect CRect_compact SecEst UnitTwist)

section Rows
open scoped LogQuad
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {x₁ x₂ : ℝ}
  [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (ℙ L)] {n : ∀ L, Ω L → ℕ}

/-- `local_isotropic_of_est` with τ, γ and all points chosen before h. -/
theorem local_isotropic_unif {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (e : Ends) (he : UnitTwist e)
    (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (d D))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f y ∂(rootM (e.r * L) (r L ω)) - ∫ y, f y ∂(Axis.target volume 1
        (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0))
    (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (N : ℕ) :
    ∃ (τ : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      (∀ a i, ∃ σ ∈ shifts 1 N, Qline (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a u, (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts 1 N, analyticOrderAt (fun z => Qline (r a.1 a.2) (z + σ)) u) ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j a => psiRow (e.h id (fun _ => 1) Complex.I a.1) (F a.1 a.2) 1 j)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
          ∀ j ∈ Icc 1 N,
            LocalO (e.h id (fun _ => 1) Complex.I a.1) (Qline (r a.1 a.2)) (F a.1 a.2) 1 j 1 ε η (w + rowSh 1 j) := by
  obtain ⟨τ₀, h0, h1, h2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx one_pos
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (Finset.Icc 1 N) (fun _ => one_mul 1) e.r_pos
    (fun j hj => phaseOn_isotropic ℙ (hl z b) (hT z b) e he r hr hν hF h32 h12 hx (Finset.mem_Icc.1 hj).1) h0
  rw [Finset.coe_Icc] at g6 g7
  have hK0 : ∀ w ∈ CRect x₁ x₂ 0 τ, w.re ≠ 0 ∧ |w.im| < 1 := fun w hw => by
    obtain ⟨m1, m2⟩ := mem_CRect₀ hw
    exact ⟨h2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith⟩
  have hn : Tendsto (fun a : Σ L, Ω L => a.1) (likely ℙ) atTop := likely_fst ℙ tendsto_id
  obtain ⟨k, p₀, k1, k2, k3, k4⟩ := exists_family (F := likely ℙ) (n := fun a : Σ L, Ω L => a.1)
    (Q := fun a : Σ L, Ω L => Qline (r a.1 a.2)) (V := shifts 1 N) (W := univ) (fun a => by
      obtain ⟨k, p, g1, g2, g3⟩ := points_line (r a.1 a.2) (shifts 1 N)
      exact ⟨k, p, g1, g2, fun u _ => g3 u⟩) (likely_count ℙ e hν) p' g4
  obtain ⟨γ, hγ, H⟩ := AF.line_unif (p := fun a => Sum.elim (p₀ a) (p' a)) (hl z b) (hT z b) e hn (fun a => r a.1 a.2)
    (fun f => tendsto_likely ℙ fun _ hε => hμ f hε)
    (CRect_compact _ _ _ _) hK0 isOpen_univ (subset_univ _) N (.of_forall fun a j hj hj' v hv u _ => by
      have := k4 a _ (mem_shifts hj hj' hv) u (mem_univ u)
      simpa only [add_assoc] using this)
  refine ⟨τ, k, k', p₀, p', γ, g1, hγ, k1, fun a u => k2 a u (mem_univ u), g5, fun h hh hh' => ?_⟩
  obtain ⟨s1, s2⟩ := bL_scales hn (likely_fst ℙ hh) (likely_fst ℙ (X := fun L => h L / L) hh')
  exact local_rows ℙ hh hh' e differentiable_id (differentiable_const _) (by simp)
    (fun a => Qline_diff _) (fun a j w hw i k hik hQ => hol_eq isClosed_singleton (hF a.1 a.2) (Qline_diff _).continuous
      (Inv.Qline_zeros _) (h_cont e differentiable_id (differentiable_const _) (by simp) (fun w hw => Har.reg_line hw) a.1) hik
      (by simpa [rowSh] using (hK0 w hw).1) hQ)
    (fun j w hw => Har.reg_line (by simpa [rowSh] using (hK0 w hw).1)) (fun a w _ => k2 a w (mem_univ w)) k3 (H _ s1 s2).rows
    g6 g3 g7

/-- `local_easyAxis_of_est` with τ, γ and all points chosen before h. -/
theorem local_easyAxis_unif {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (e : Ends) (he : UnitTwist e)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) (d D))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cyl ∘ r L ω)) - ∫ y, f (zeta y) ∂(Axis.target volume (Real.arcosh Δ)
        (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0))
    (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π) (N : ℕ) :
    ∃ (τ : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      (∀ a i, ∃ σ ∈ shifts (Real.arcosh Δ) N, Qcirc (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.re ∈ Ico 0 (0 + 2*π)},
        (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts (Real.arcosh Δ) N, analyticOrderAt (fun z => Qcirc (r a.1 a.2) (z + σ)) u) ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j a => psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (F a.1 a.2)
        (Real.arcosh Δ) j) (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
          ∀ j ∈ Icc 1 N, LocalO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (Qcirc (r a.1 a.2)) (F a.1 a.2)
            (Real.arcosh Δ) j 1 ε η (w + rowSh (Real.arcosh Δ) j) := by
  have hU : IsOpen (Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) := isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)
  obtain ⟨τ₀, h0, h1, h2⟩ := Inv.exists_margin hU h12 hx (Real.arcosh_pos hΔ)
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (Finset.Icc 1 N) (fun _ => one_mul 1) e.r_pos
    (fun j hj => phaseOn_easyAxis ℙ hΔ (hl z b) (hT z b) e he r hr hν hF h32 h12 hx (Finset.mem_Icc.1 hj).1) h0
  rw [Finset.coe_Icc] at g6 g7
  have hK : ∀ w ∈ CRect x₁ x₂ 0 τ, (0 < w.re ∧ w.re < 2*π ∧ w.re ≠ π) ∧ |w.im| < Real.arcosh Δ := fun w hw => by
    obtain ⟨m1, m2⟩ := mem_CRect₀ hw
    exact ⟨h2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith⟩
  have hK0 : ∀ w ∈ CRect x₁ x₂ 0 τ, Real.sin w.re ≠ 0 ∧ |w.im| < Real.arcosh Δ :=
    fun w hw => ⟨Har.sin_ne (hK w hw).1.1 (hK w hw).1.2.1 (hK w hw).1.2.2, (hK w hw).2⟩
  have hKa : ∀ w ∈ CRect x₁ x₂ 0 τ, w.re ∈ Ioo (0:ℝ) (0 + 2*π) :=
    fun w hw => ⟨(hK w hw).1.1, by linarith [(hK w hw).1.2.1]⟩
  have hn : Tendsto (fun a : Σ L, Ω L => a.1) (likely ℙ) atTop := likely_fst ℙ tendsto_id
  obtain ⟨k, p₀, k1, k2, k3, k4⟩ := exists_family (F := likely ℙ) (n := fun a : Σ L, Ω L => a.1)
    (Q := fun a : Σ L, Ω L => Qcirc (r a.1 a.2)) (V := shifts (Real.arcosh Δ) N) (W := {u : ℂ | u.re ∈ Ico (0:ℝ) (0 + 2*π)})
    (fun a => points_circ (r a.1 a.2) (shifts (Real.arcosh Δ) N) 0) (likely_count ℙ e hν) p' g4
  have hU' : IsOpen {u : ℂ | u.re ∈ Ioo (0:ℝ) (0 + 2*π)} := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨γ, hγ, H⟩ := AF.circ_unif (p := fun a => Sum.elim (p₀ a) (p' a)) hΔ (hl z b) (hT z b) rfl e hn (fun a => r a.1 a.2)
    (fun f => tendsto_likely ℙ fun _ hε => hμ f hε)
    (CRect_compact _ _ _ _) hK0 hU' hKa N (.of_forall fun a j hj hj' v hv u hu => by
      have := k4 a _ (mem_shifts hj hj' hv) u (Ioo_subset_Ico_self hu)
      simpa only [add_assoc] using this)
  refine ⟨τ, k, k', p₀, p', γ, g1, hγ, k1, k2, g5, fun h hh hh' => ?_⟩
  obtain ⟨s1, s2⟩ := bL_scales hn (likely_fst ℙ hh) (likely_fst ℙ (X := fun L => h L / L) hh')
  exact local_rows ℙ hh hh' e Complex.differentiable_sin Complex.differentiable_cos
    (Har.sin_eta _) (fun a => Qcirc_diff _) (fun a j w hw i k hik hQ => hol_eq
      (isClosed_eq Real.continuous_sin continuous_const) (hF a.1 a.2) (Qcirc_diff _).continuous (Inv.Qcirc_zeros _)
      (h_cont e Complex.differentiable_sin Complex.differentiable_cos (Har.sin_eta _) (fun w hw => Har.reg_circ hw) a.1) hik
      (by simpa [rowSh] using (hK0 w hw).1) hQ) (fun j w hw => Har.reg_circ (by simpa [rowSh] using (hK0 w hw).1))
    (fun a w hw => k2 a w (Ioo_subset_Ico_self (hKa w hw))) k3 (H _ s1 s2).rows g6 g3 g7

end Rows

#print axioms AF.local_isotropic_unif
#print axioms AF.local_easyAxis_unif
end XXZ.AnnalsGibbs.TBA.Trunc.AF

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.AF
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open Raw (likely)
open Trunc (ZeroList Contours LocalO shifts psiRow rowSh mul)
open Har (Rect)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν x₁ x₂ : ℝ}

set_option quotPrecheck false

/-! ### Δ = 1 -/

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
include hl

variable [∀ L, Nonempty (Sector L (m L))] (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)
  (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)

local notation "𝐅[" i "]" => fusedT (ends per a g) id (fun _ => 1) 1 (Sigma.fst i) (f (Sigma.fst i) (Sigma.snd i))
local notation "𝐡[" i "]" => (ends per a g).h id (fun _ => 1) Complex.I (Sigma.fst i)
local notation "𝐐[" i "]" => Qline (r (Sigma.fst i) (Sigma.snd i))
local notation "ℙ" => gibbsD 1 per a g V b

include hF hm hT hν hν' hn hz hr h12 hx in
/-- **The common contours near a compact interval at Δ = 1**, for all rows k ≤ N: there are τ, γ > 0 and lists of points, p₀ the
zeros of the shifted Baxter polynomials and p' the zeros of the functions 1 + Ψ_k, such that for every h_L → ∞, h_L = o(L), the
estimates `Trunc.LocalO` hold on the common contours of both scales in {x₁-τ ≤ Re w ≤ x₂+τ, |Im w| ≤ τ}, with probability tending
to one (`Trunc.Contours`). -/
theorem contours_isotropic (N : ℕ) :
    ∃ (τ : ℝ) (k k' : (Σ L, Sector L (m L)) → ℕ) (p₀ : ∀ i, Fin (k i) → ℂ) (p' : ∀ i, Fin (k' i) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      (∀ i n, ∃ σ ∈ shifts 1 N, 𝐐[i] (p₀ i n + σ) = 0) ∧
      (∀ i u, (mul (p₀ i) u : ℕ∞) = ∑ σ ∈ shifts 1 N, analyticOrderAt (fun w => 𝐐[i] (w + σ)) u) ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j i => psiRow 𝐡[i] 𝐅[i] 1 j) (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        Contours (likely ℙ) (fun i => i.1) (fun i => h i.1) (fun i => Sum.elim (p₀ i) (p' i)) (CRect x₁ x₂ 0 τ) γ
          fun i ε η w => ∀ j ∈ Icc 1 N, LocalO 𝐡[i] 𝐐[i] 𝐅[i] 1 j 1 ε η (w + rowSh 1 j) := by
  obtain ⟨τ, k, k', p₀, p', γ, H⟩ := Trunc.AF.local_isotropic_unif (b := b) (z := z) ℙ hl hT
    (ends per a g) (ends_unit per a g) r (conj_isotropic hF hr) (num hn _ _) (hol_isotropic hF hr)
    (fun _ hD => sec_isotropic hF hm hl hT hν (by linarith) hn hz hD)
    (Original.prob_isotropic hl hT hF hr hm hν hν' hn hz) h12 hx N
  exact ⟨τ, k, k', p₀, p', γ, H⟩
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
include hΔ hl

variable [∀ L, Nonempty (Sector L (m L))] (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hm : ∀ L, m L ≤ L) (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)
  (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π)

local notation "𝐅[" i "]" =>
  fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) (Sigma.fst i) (f (Sigma.fst i) (Sigma.snd i))
local notation "𝐡[" i "]" => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Sigma.fst i)
local notation "𝐐[" i "]" => Qcirc (r (Sigma.fst i) (Sigma.snd i))
local notation "ℙ" => gibbsD Δ per a g V b

include hF hm hT hν hν' hn hz hr h12 hx in
/-- **The common contours near a compact interval for Δ > 1**, t = arcosh Δ: the statement of `contours_isotropic` for a compact
interval in (0,2π) without π; the multiplicities of the points p₀ are those in one period, 0 ≤ Re u < 2π. -/
theorem contours_easyAxis (N : ℕ) :
    ∃ (τ : ℝ) (k k' : (Σ L, Sector L (m L)) → ℕ) (p₀ : ∀ i, Fin (k i) → ℂ) (p' : ∀ i, Fin (k' i) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      (∀ i n, ∃ σ ∈ shifts (Real.arcosh Δ) N, 𝐐[i] (p₀ i n + σ) = 0) ∧
      (∀ i, ∀ u ∈ {u : ℂ | u.re ∈ Ico 0 (0 + 2*π)},
        (mul (p₀ i) u : ℕ∞) = ∑ σ ∈ shifts (Real.arcosh Δ) N, analyticOrderAt (fun w => 𝐐[i] (w + σ)) u) ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j i => psiRow 𝐡[i] 𝐅[i] (Real.arcosh Δ) j) (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        Contours (likely ℙ) (fun i => i.1) (fun i => h i.1) (fun i => Sum.elim (p₀ i) (p' i)) (CRect x₁ x₂ 0 τ) γ
          fun i ε η w => ∀ j ∈ Icc 1 N, LocalO 𝐡[i] 𝐐[i] 𝐅[i] (Real.arcosh Δ) j 1 ε η (w + rowSh (Real.arcosh Δ) j) := by
  obtain ⟨τ, k, k', p₀, p', γ, H⟩ := Trunc.AF.local_easyAxis_unif (b := b) (z := z) ℙ hΔ hl hT (ends per a g) (ends_unit per a g) r (conj_easyAxis hF hr) (num hn _ _) (hol_easyAxis hF hr)
    (fun _ hD => sec_easyAxis hF hΔ hm hl hT hν (by linarith) hn hz hD)
    (Original.prob_easyAxis hΔ hl hT hF hr hm hν hν' hn hz) h12 hx N
  exact ⟨τ, k, k', p₀, p', γ, H⟩
end EasyAxis

#print axioms AF.contours_isotropic
#print axioms AF.contours_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.AF
end
