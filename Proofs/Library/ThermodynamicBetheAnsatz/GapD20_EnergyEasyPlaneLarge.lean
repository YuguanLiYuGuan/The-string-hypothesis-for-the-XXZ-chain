import AnnalsGibbs.ClaudeTBACheckE
import AnnalsGibbs.ClaudeTBAGapD4

/-!
The energy from the rapidities for the Gibbs laws of the chain (14_limits.tex, l. 88-105).  E_ψ is the eigenvalue of 𝐇 on a vector
sampled from a joint eigenbasis of 𝐇 and N, either with the Gibbs probabilities at (b,z), z ≤ 0, or with the probabilities
conditioned on N = M_L, where M_L/L → ν.  If p = P, then N/L → ν and E_ψ/L → e in probability under both laws.  Together with
the weak convergence (1.6) of the measures μ_L of the roots this gives

  lim_{δ↓0} limsup_L Prob(|E_ψ/L - ∫_{dist(Re w,0) ≥ δ} 𝓔 dμ_L| > ε) = 0.

For Δ = cos πα with 1/2 < α < 1 the roots are the translates by iπ of roots that satisfy (1.6) at (1-α,-b,z).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Chain
open Lim Asg
open Axis (Cyl)
open Raw (cutR cutC cutP)
open scoped LogQuad

section Laws
variable {J h hL hR Δ φ : ℝ} {per : Bool}

/-- The two Gibbs laws of Theorem A on the vectors of a joint eigenbasis: the full ensemble at (b,z), or the law conditioned on
N = M_L with M_L/L → ν. -/
def GibbsLaws (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b z ν : ℝ) (μ : ∀ n, Measure (Conf (n+2))) : Prop :=
  (∀ n, μ n = (B n).law b z) ∨
    ∃ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) ∧ ∀ n, μ n = (B n).secLaw b (M n)

theorem exp_prob {μ : ∀ n, Measure (Conf (n+2))} [∀ n, IsFiniteMeasure (μ n)] {A : ∀ n, Set (Conf (n+2))} {c : ℝ}
    (hc : 0 < c) (h : ∀ᶠ n in atTop, (μ n).real (A n) ≤ 2 * Real.exp (-(c * (n+2 : ℕ)))) :
    Tendsto (fun n => μ n (A n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exp_len hc 2)
      (Eventually.of_forall fun n => measureReal_nonneg) h
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  exact h2.congr fun n => ofReal_measureReal (measure_ne_top _ _)

theorem prob_lt {μ : ∀ n, Measure (Conf (n+2))} {x : ∀ n, Conf (n+2) → ℝ} {ε : ℝ}
    (h : Tendsto (fun n => μ n {i | ε ≤ x n i}) atTop (𝓝 0)) : Tendsto (fun n => μ n {i | ε < x n i}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le) fun n => measure_mono fun i hi => by
    rw [mem_ofPred_eq] at hi ⊢; exact hi.le

variable {P ν e S : ℝ → ℝ → ℝ} (Q : EqFun P ν e S)
include Q

/-- **Number and energy under both Gibbs laws.**  Let p = P and let z ≤ 0 be the solution of P_z(b,z) = ν₀ - 1/2.  Then N/L → ν₀
and E_ψ/L → e(b,z) in probability, in the full ensemble and conditioned on N = M_L with M_L/L → ν₀. -/
theorem EqFun.laws (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z)))
    {B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)} {b z ν₀ : ℝ} (hz : z ≤ 0) (h0 : 0 < ν₀) (h1 : ν₀ ≤ 1/2)
    (hd : HasDerivAt (fun z => P b z) (ν₀ - 1/2) z) {μ : ∀ n, Measure (Conf (n+2))} (hμ : GibbsLaws B b z ν₀ μ) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => μ n {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν₀|}) atTop (𝓝 0) ∧
      Tendsto (fun n => μ n {i | ε ≤ |(B n).E i / (n+2 : ℕ) - e b z|}) atTop (𝓝 0) := by
  have e1 : ν b z = ν₀ := by linarith [(Q.deriv_z b z hz).unique hd]
  rcases hμ with hμ | ⟨M, hM, hμ⟩
  · have h2 := gibbs_concentration hP B (Q.deriv_b b z hz) hd
    rw [add_sub_cancel] at h2
    obtain ⟨c, c0, hc⟩ := h2.1 ε hε
    simp only [hμ]
    exact ⟨exp_prob c0 (hc.mono fun n hn => hn.1), exp_prob c0 (hc.mono fun n hn => hn.2)⟩
  · have h2 : SectorLaw B M b (S b z) (e b z) :=
      sector_law B hP (Q.deriv_b b z hz) hd h0 (by linarith) hM (by rw [Q.value b z hz, e1])
    obtain ⟨c, c0, hc⟩ := h2.energy ε hε
    simp only [hμ]
    refine ⟨?_, exp_prob c0 hc⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.1 hM) ε hε] with n hn
    have h3 : {i | (B n).M i = M n} ∩ {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν₀|} = ∅ := by
      ext i
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hi
      rw [hi]
      exact hn
    unfold EigBasis.secLaw
    rw [cond_apply (meas_conf _), h3, measure_empty, mul_zero]

end Laws

/-! ### The energy for Δ ≥ 1 and in the easy plane -/

section Energy
variable {J h hl hR φ : ℝ} {per : Bool} {N : ℕ → ℕ} {m : ∀ n, Conf (n+2) → ℕ}

/-- **The energy from the rapidities, Δ = 1** (14_limits.tex, l. 98-104): for the eigenvalue E_ψ of 𝐇 under the two Gibbs laws of
Theorem A, from p = P and the convergence (1.6) of the measures μ_L = N_L⁻¹Σ_iδ_{w_i}, N_L = rL. -/
theorem energy_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl' : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hP : ∀ b z, Tendsto (freeE J h hl hR φ per 1 b z) atTop (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b))))
    {B : ∀ n, EigBasis (bH J h hl hR 1 φ per n)} {b z ν₀ : ℝ} (hz : z ≤ 0) (h0 : 0 < ν₀) (h1 : ν₀ ≤ 1/2)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν₀ - 1/2) z)
    {μ : ∀ n, Measure (Conf (n+2))} (hμ : GibbsLaws B b z ν₀ μ) (r : ∀ n i, Fin (m n i) → OnePoint ℂ)
    (hA : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {i | ε ≤ |∫ p, f p ∂(rootM (N n) (r n i)) -
      ∫ p, f p ∂(Axis.target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun n => μ n {i | ε < ‖(((B n).E i / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ p, cutR δ p ∂(rootM (N n) (r n i))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  refine Raw.energy_weak_isotropic μ (hl' z b) (hT z b) r (fun n i => (B n).E i / (n+2 : ℕ)) hA (fun ε hε => ?_) hε
  exact prob_lt ((eqFun_isotropic hl' hT).laws hP hz h0 h1 hd hμ hε).2

/-- **The energy from the rapidities, Δ > 1** (14_limits.tex, l. 98-104), on the cylinder with its two ends. -/
theorem energy_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl' : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hP : ∀ b z, Tendsto (freeE J h hl hR φ per Δ b z) atTop (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))))
    {B : ∀ n, EigBasis (bH J h hl hR Δ φ per n)} {b z ν₀ : ℝ} (hz : z ≤ 0) (h0 : 0 < ν₀) (h1 : ν₀ ≤ 1/2)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν₀ - 1/2) z)
    {μ : ∀ n, Measure (Conf (n+2))} (hμ : GibbsLaws B b z ν₀ μ) (r : ∀ n i, Fin (m n i) → ℂ ⊕ Bool)
    (hA : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {i | ε ≤
      |∫ q, f (zeta q) ∂(rootM (N n) (cyl ∘ r n i)) - ∫ q, f (zeta q) ∂(Axis.target volume (Real.arcosh Δ)
        (fun j x => T z b j x - holes (l z b) (T z b) j x) (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun n => μ n {i | ε < ‖(((B n).E i / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ c, cutC (Real.arcosh Δ) δ c ∂(rootM (N n) (cyl ∘ r n i))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  refine Raw.energy_weak_easyAxis μ hΔ (hl' z b) (hT z b) r (fun n i => (B n).E i / (n+2 : ℕ)) hA (fun ε hε => ?_) hε
  exact prob_lt ((eqFun_easyAxis hΔ hl' hT).laws hP hz h0 h1 hd hμ hε).2

/-- **The energy from the rapidities, Δ = cos πα, 0 < α ≤ 1/2** (14_limits.tex, l. 98-104); p = P is needed at the rational angles
only. -/
theorem energy_easyPlane (hJ : J ≠ 0) (hr : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z,
      Tendsto (freeE J h hl hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z))) {α : ℝ} {K : ℕ∞}
    (hK : Plane.IsLen α K)
    {B : ∀ n, EigBasis (bH J h hl hR (Real.cos (π * α)) φ per n)} {b z ν₀ : ℝ} (hz : z ≤ 0) (h0 : 0 < ν₀) (h1 : ν₀ ≤ 1/2)
    (hd : HasDerivAt (fun z => Plane.Pr α b z) (ν₀ - 1/2) z)
    {μ : ∀ n, Measure (Conf (n+2))} (hμ : GibbsLaws B b z ν₀ μ) (r : ∀ n i, Fin (m n i) → ℂ ⊕ Bool)
    (hA : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {i | ε ≤
      |∫ q, f (zeta q) ∂(rootM (N n) (cylP ∘ r n i)) - ∫ q, f (zeta q) ∂((Plane.target α K (Plane.rhoE K α b z)
        (Plane.tauE K α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun n => μ n {i | ε < ‖(((B n).E i / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ c, cutP (π*α) δ c ∂(rootM (N n) (cylP ∘ r n i))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  refine Raw.energy_weak_easyPlane μ hK b z r (fun n i => (B n).E i / (n+2 : ℕ)) hA (fun ε hε => ?_) hε
  obtain ⟨Q, hP⟩ := (plane_both (h := h) (hL := hl) (hR := hR) (φ := φ) (per := per) hJ hr).1 hK
  exact prob_lt (Q.laws hP hz h0 h1 hd hμ hε).2

/-- **The energy from the rapidities, Δ = cos πα < 0, 1/2 < α < 1**, by the rule of Definition 1.1: E_ψ is the eigenvalue of 𝐇 at
Δ, the roots w_i satisfy (1.6) at (1-α,-b,z), and μ_L is the measure of the roots w_i + iπ. -/
theorem energy_easyPlane_large (hJ : J ≠ 0) (hr : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z,
      Tendsto (freeE J h hl hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z))) {α : ℝ} {K : ℕ∞}
    (hK : Plane.IsLen (1-α) K)
    {B : ∀ n, EigBasis (bH J h hl hR (Real.cos (π * α)) φ per n)} {b z ν₀ : ℝ} (hz : z ≤ 0) (h0 : 0 < ν₀) (h1 : ν₀ ≤ 1/2)
    (hd : HasDerivAt (fun z => Plane.Pr (1-α) (-b) z) (ν₀ - 1/2) z)
    {μ : ∀ n, Measure (Conf (n+2))} (hμ : GibbsLaws B b z ν₀ μ) (r : ∀ n i, Fin (m n i) → ℂ ⊕ Bool)
    (hA : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {i | ε ≤
      |∫ q, f (zeta q) ∂(rootM (N n) (cylP ∘ r n i)) - ∫ q, f (zeta q) ∂((Plane.target (1-α) K (Plane.rhoE K (1-α) (-b) z)
        (Plane.tauE K (1-α) (-b) z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun n => μ n {i | ε < ‖(((B n).E i / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ c, cutP (π*α) δ c ∂(rootM (N n) (cylP ∘ Ang.shiftP ∘ r n i))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Q, hP⟩ := (plane_both (h := h) (hL := hl) (hR := hR) (φ := φ) (per := per) hJ hr).2 hK
  have h2 := Raw.energy_weak_easyPlane μ hK (-b) z r (fun n i => -((B n).E i / (n+2 : ℕ))) hA (fun ε hε => by
    have h3 : ∀ n i, |-((B n).E i / (n+2 : ℕ)) - Plane.enE K (1-α) (-b) z| =
        |(B n).E i / (n+2 : ℕ) - -Plane.enE K (1-α) (-b) z| := fun n i => by rw [← abs_neg]; congr 1; ring
    simp only [h3]
    exact prob_lt (Q.laws hP hz h0 h1 hd hμ hε).2) hε
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  have e1 : ∀ n i, ‖(((B n).E i / (n+2 : ℕ) : ℝ) : ℂ) - ∫ c, cutP (π*α) δ c ∂(rootM (N n) (cylP ∘ Ang.shiftP ∘ r n i))‖ =
      ‖((-((B n).E i / (n+2 : ℕ)) : ℝ) : ℂ) - ∫ c, cutP (π*(1-α)) δ c ∂(rootM (N n) (cylP ∘ r n i))‖ := fun n i => by
    have e2 := Raw.integral_cutP (N n) (Ang.shiftP ∘ r n i) (π*α) hδ'
    have e3 := Raw.integral_cutP (N n) (r n i) (π*(1-α)) hδ'
    have e4 : ∀ k, cutP (π*α) δ (cylP ((Ang.shiftP ∘ r n i) k)) = -cutP (π*(1-α)) δ (cylP (r n i k)) := fun k => by
      rw [show π*(1-α) = π - π*α by ring]; exact Raw.cutP_shift _ _ _
    simp only [e4, Finset.sum_neg_distrib, mul_neg] at e2
    rw [e2, e3, ← norm_neg]
    congr 1
    push_cast
    ring
  simp only [e1]

end Energy

#print axioms EqFun.laws
#print axioms energy_isotropic
#print axioms energy_easyAxis
#print axioms energy_easyPlane
#print axioms energy_easyPlane_large
end XXZ.AnnalsGibbs.TBA.Chain
end
