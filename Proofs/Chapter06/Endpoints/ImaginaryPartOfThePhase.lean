import AFZInvCore
import AnnalsGibbs.ClaudeTBAGapC29
import Bridge.SixChainIso
import Bridge.SixChainAxis
import Bridge.SixChainPlane

/-!
The inversion estimates and the imaginary value are events under the very same
law. For the latter, the positive lower bound in PhaseOn suffices. Multiplying
the phase quotient by i leaves the logarithmic derivative unchanged.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Lim Axis Seg Asg TBA.Inv TBA.Trunc Plane
open Raw (likely)
open Gibbs.Bond (pressure)
open scoped LogQuad
set_option autoImplicit false

section Phase
open Pairs

/-- Once the change in the real part of the scaled phase is at least one,
some half-integer is attained by the scaled phase of iΨ. -/
theorem imaginary_of_phaseOn {Ψ : ℂ → ℂ} {x₁ x₂ τ σ N b₀ M : ℝ}
    (h : PhaseOn (Har.Rect x₁ x₂ 0 τ) σ N b₀ M Ψ) (hσ : σ * σ = 1) (hN : 0 < N)
    (hτ : 0 < τ) (h12 : x₁ ≤ x₂) (hw : 1 ≤ N * (b₀ * (x₂ - x₁))) :
    ∃ x ∈ Icc x₁ x₂, (Ψ x).re = 0 := by
  rw [Rect_eq_Box] at h
  let Φ := fun w => Complex.I * Ψ w
  obtain ⟨p, hp⟩ := exists_P (Box_open _ _ _) (Box_convex _ _ _) (Ψ := Φ)
    (h.hol.const_mul _) (fun w hw => mul_ne_zero Complex.I_ne_zero (h.ne w hw)) hσ hN
  have hd : ∀ w ∈ Box (x₁ - τ) (x₂ + τ) τ, HasDerivAt p (Har.dph σ N Ψ w) w := fun w hw' => by
    have h1 := (hp w hw').1
    unfold Har.dph Φ at h1
    rw [logDeriv_const_mul w _ Complex.I_ne_zero] at h1
    exact h1
  have hin : ∀ x ∈ Icc x₁ x₂, x ∈ Ioo (x₁ - τ) (x₂ + τ) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 := slice hd h.low hτ (hin x₁ (left_mem_Icc.mpr h12)) (hin x₂ (right_mem_Icc.mpr h12)) h12
  have h2 : 1 ≤ N * (p x₂).re - N * (p x₁).re := by
    rw [← mul_sub]
    exact hw.trans (mul_le_mul_of_nonneg_left h1 hN.le)
  have hc : ContinuousOn (fun x : ℝ => N * (p x).re) (Icc x₁ x₂) := by
    intro x hx
    exact (continuousAt_const.mul
      (Complex.continuous_re.continuousAt.comp
        ((hd _ (real_mem hτ (hin x hx))).continuousAt.comp Complex.continuous_ofReal.continuousAt))).continuousWithinAt
  let k : ℤ := ⌈N * (p x₁).re - 1/2⌉
  have hk : (k:ℝ) + 1/2 ∈ Icc (N * (p x₁).re) (N * (p x₂).re) := by
    have ha : N * (p x₁).re - 1/2 ≤ k := Int.le_ceil _
    have hb : (k:ℝ) < N * (p x₁).re - 1/2 + 1 := Int.ceil_lt_add_one _
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x,hx,heq⟩ := intermediate_value_Icc h12 hc hk
  have hi := (pos_iff_level hσ hN (hp _ (real_mem hτ (hin x hx))).2).2 ⟨k, heq⟩
  refine ⟨x, hx, ?_⟩
  simpa [Φ] using congrArg Complex.im hi

theorem imaginary_likely {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ℙ : ∀ n, Measure (Ω n)}
    {Ψ : (Σ L, Ω L) → ℂ → ℂ} {σ x₁ x₂ : ℝ} {q : ℕ} (hσ : σ * σ = 1) (hq : 0 < q) (h12 : x₁ < x₂)
    (h : ∃ τ b₀ M : ℝ, 0 < τ ∧ 0 < b₀ ∧ ∀ᶠ a in likely ℙ, PhaseOn (Har.Rect x₁ x₂ 0 τ) σ ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ a)) :
    ∀ᶠ a in likely ℙ, ∃ x ∈ Icc x₁ x₂, (Ψ a x).re = 0 := by
  obtain ⟨τ, b₀, M, hτ, hb, hP⟩ := h
  have hN : Tendsto (fun L : ℕ => ((q * L : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hq)
  have h1 := likely_fst ℙ hN
  filter_upwards [hP, h1.eventually_gt_atTop 0, h1.eventually_ge_atTop (1/(b₀ * (x₂ - x₁)))] with a hp hn hw
  exact imaginary_of_phaseOn hp hσ hn hτ h12.le ((div_le_iff₀ (mul_pos hb (sub_pos.mpr h12))).mp hw)

end Phase

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
  (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) (C : Chains (ruleZ model_rational) ν)
include hl hT hν0 hν1 hz

theorem close_isotropicC {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law 1 b), ∀ x ∈ Icc x₁ x₂,
      RowClose (C.e.h id (fun _ => 1) Complex.I a.1) (rowsR C a.1 a.2) j 1 (x + rowSh 1 j) := by
  obtain ⟨-, hr, -, hF, h32⟩ := data_isotropicC hl hT hν0 hν1 hz C
  have h1 := close_axis (P := C.law 1 b) (F := rowsR C)
    (Q := fun L ω => Qline fun k => Regime.toSph (C.r L ω k)) differentiable_id (differentiable_const (1:ℂ)) C.e one_pos
    (fun L ω => geo_line (hr L ω)) (by simpa only [Complex.ofReal_one, one_mul] using hF)
    (fun D hD => by simpa only [Complex.ofReal_one, one_mul] using (h32 D hD).p1) hx hj
  simpa only [Complex.ofReal_one, one_mul] using h1

theorem imaginary_isotropicC {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law 1 b), ∃ x ∈ Icc x₁ x₂,
      (psiRow (C.e.h id (fun _ => 1) Complex.I a.1) (rowsR C a.1 a.2) 1 j x).re = 0 := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_isotropicC hl hT hν0 hν1 hz C
  exact imaginary_likely (one_mul 1) C.e.r_pos h12 (phaseOn_isotropic (C.law 1 b) (nonlinear_iff.2 (hl z b))
    (linear_iff.2 (hT z b)) C.e he _ hr hν hF h32 h12.le hx hj)

end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
  (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b)) {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (ν - 1 / 2) z) (C : Chains (ruleZ (model_trigonometric hΔ)) ν)
include hΔ hl hT hν0 hν1 hz

theorem close_easyAxisC {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, Real.sin x ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law Δ b), ∀ x ∈ Icc x₁ x₂,
      RowClose (C.e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (rowsC hΔ C a.1 a.2)
        j 1 (x + rowSh (Real.arcosh Δ) j) := by
  obtain ⟨-, hr, -, hF, h32⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  exact close_axis (Q := fun L ω => Qcirc (C.r L ω)) Complex.differentiable_sin Complex.differentiable_cos C.e
    (Real.arcosh_pos hΔ) (fun L ω => geo_circ _ (hr L ω)) hF (fun D hD => (h32 D hD).p1) hx hj

theorem imaginary_easyAxisC {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2 * π ∧ x ≠ π)
    {j : ℕ} (hj : 1 ≤ j) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law Δ b), ∃ x ∈ Icc x₁ x₂,
      (psiRow (C.e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (rowsC hΔ C a.1 a.2)
        (Real.arcosh Δ) j x).re = 0 := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  exact imaginary_likely (one_mul 1) C.e.r_pos h12 (phaseOn_easyAxis (C.law Δ b) hΔ (nonlinear_circ hl z b)
    (linear_circ hT z b) C.e he C.r hr hν hF h32 h12.le hx hj)

end EasyAxis

section EasyPlane
variable {α : ℝ} {Λ : ℕ∞} {K : Lines.Rule (π*α)} {b z ν : ℝ} (hL : IsLen α Λ)
  (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z)
  (C : Chains (rulePlane K) ν)
include hν0 hν1 hz

include hL in
theorem close_ordinaryC {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {j : ℕ} (h1 : 1 ≤ j) (h2 : ((j+1:ℕ):ℕ∞) ≤ Λ) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law (Real.cos (π*α)) b), ∀ x ∈ Icc x₁ x₂,
      RowClose (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (rowsP C a.1 a.2)
        (row α j).u (row α j).v (x + rowTau α j) := by
  obtain ⟨-, hr, -, hF, h32⟩ := data_planeC hL.pos hL.le_half hν0 hν1 hz C
  exact close_ordinary C.e hr hF hL (fun i hi hi' => (h32 i hi (hL.eq_len ▸ hi')).p1) h1 h2 hx

include hL in
theorem imaginary_ordinaryC {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : ((j+1:ℕ):ℕ∞) ≤ Λ) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law (Real.cos (π*α)) b), ∃ x ∈ Icc x₁ x₂,
      (psiP (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (rowsP C a.1 a.2) α j x).re = 0 := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_planeC hL.pos hL.le_half hν0 hν1 hz C
  exact imaginary_likely (sg_sq α j) C.e.r_pos h12 (phaseOn_ordinary (C.law (Real.cos (π*α)) b) hL b z C.e he _ hr hν hF
    (fun i hi hi' => h32 i hi (hL.eq_len ▸ hi')) h12.le hx h1 h2)

end EasyPlane

section Terminal
variable {α : ℝ} {J : ℕ} {K : Lines.Rule (π*α)} {b z ν : ℝ} (hJ : Complete α J)
  (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z)
  (C : Chains (rulePlane K) ν)
include hJ hν0 hν1 hz

theorem close_terminalC {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (b' : Bool) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law (Real.cos (π*α)) b), ∀ x ∈ Icc x₁ x₂,
      TerminalClose (C.e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (rowsP C a.1 a.2)
        (lastTy α J b').2.1 (lastTy α J b').2.2 (x + (lastTy α J b').1) := by
  obtain ⟨-, hr, -, hF, h32⟩ := data_planeC hJ.pos hJ.le_half hν0 hν1 hz C
  exact close_terminal C.e hr hF hJ (fun i hi hi' => (h32 i hi (hJ.isLen.eq_len ▸ hi')).p1) hx b'

theorem imaginary_terminalC {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (b' : Bool) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law (Real.cos (π*α)) b), ∃ x ∈ Icc x₁ x₂,
      (psiL (signJ α J (C.e.r * C.m a.1)) (rowsP C a.1 a.2) α J b' x).re = 0 := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_planeC hJ.pos hJ.le_half hν0 hν1 hz C
  have hs : lastSg α J b' * lastSg α J b' = 1 := by cases b' <;> simp [lastSg, sg_sq]
  exact imaginary_likely hs C.e.r_pos h12 (phaseOn_terminal (C.law (Real.cos (π*α)) b) hJ.isLen b z C.e he _ hr hν hF
    (fun i hi hi' => h32 i hi (hJ.isLen.eq_len ▸ hi')) h12.le hx rfl
    (ς := fun a => signJ α J (C.e.r * C.m a.1)) (fun a => signJ_sq _ _ _) (fun a => signJ_turn hJ hJ.pos _) b')

end Terminal

#print axioms imaginary_of_phaseOn
#print axioms close_isotropicC
#print axioms close_easyAxisC
#print axioms close_ordinaryC
#print axioms close_terminalC
#print axioms imaginary_isotropicC
#print axioms imaginary_easyAxisC
#print axioms imaginary_ordinaryC
#print axioms imaginary_terminalC
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
