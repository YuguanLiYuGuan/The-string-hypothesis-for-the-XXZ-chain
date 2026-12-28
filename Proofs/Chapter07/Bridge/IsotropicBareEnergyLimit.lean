import Bridge.StepsEnergyBase

/-!
The energy from the rapidities (14_limits.tex:76-105) for the finite chains.

For every ε > 0

  lim_{δ↓0} limsup_L Prob(|E_ψ/L - ∫_{dist(Re w,0) ≥ δ} 𝓔(w) dμ_L| > ε) = 0,

where ψ runs through a joint eigenbasis of 𝐇, N and the transfer matrices, w are the roots of its Baxter polynomials, μ_L is the
measure (1.3) and 𝓔 is the bare energy (7.1), `bare`.  Prob is the full Gibbs law or the law conditioned on N = M_L with
M_L/L → ν, where p_z(b,z) = ν - 1/2, 0 < ν ≤ 1/2.  There is no premise besides these data.

* `energy_isotropic`: Δ = ±1;
* `energy_easyAxis`: the anisotropies ±Δ, Δ > 1, with the distance on the circle ℝ/2πℤ;
* `energy_easyPlane`: the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not, in the transformed convention;
* `energy_easyPlane_large`: Δ = cos πα, 1/2 < α < 1, for the eigenvalues and the roots of the chain itself.

`turn neg` is the change of sign of Δ, b and E_ψ in 01_statement.tex:30-38.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Main Lines LinesAxis Lim Raw Asg
open Axis (Cyl)
open scoped LogQuad
open Gibbs.Bond (pressure)

section
variable {J h' b z ν : ℝ} {e : Boundary}

/-- The two laws of Theorem A as laws of the library. -/
theorem laws_lib {D : ℝ} (B : ∀ n, JointBasis J h' D e n) {μ : ∀ n, Measure (Spins (n+2))}
    (hμ : (μ = fun n => (B n).gibbs b z) ∨ ∃ M : ℕ → ℕ, (∀ n, M n ≤ n+2) ∧
      Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) ∧ μ = fun n => (B n).sector b z (M n)) :
    Chain.GibbsLaws (fun n => (B n).toLib) b z ν μ := by
  rcases hμ with rfl | ⟨M, -, hM, rfl⟩
  · exact .inl fun n => (B n).gibbs_eq b z
  · exact .inr ⟨M, hM, fun n => (B n).sector_eq b z (M n)⟩

/-- **The energy from the rapidities at Δ = ±1** (14_limits.tex:97-103), 𝓔(w) = 4/(1+w²). -/
theorem energy_isotropic (hJ : J ≠ 0) {neg : Bool} (B : ∀ n, JointBasis J h' (turn neg 1) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit} (hw : ∀ n, RootsZ 0 rational (B n) (w n))
    (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b 1) (ν - 1/2) z) {μ : ∀ n, Measure (Spins (n+2))}
    (hμ : (μ = fun n => (B n).gibbs (turn neg b) z) ∨ ∃ M : ℕ → ℕ, (∀ n, M n ≤ n+2) ∧
      Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) ∧ μ = fun n => (B n).sector (turn neg b) z (M n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun n => μ n {i | ε < ‖((turn neg ((B n).E i) / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiR 1 1 x ∂(rational.rootMeasure (e.r * (n+2)) (w n i))‖}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨l₀, T₀, h1, h2, -⟩ := Main.lemma_4_1_isotropic z
  obtain ⟨l, T, hl, hT, -, -⟩ := Main.family_line ⟨(h1 b).1, (h1 b).2.1⟩ ⟨(h2 b).1, (h2 b).2.1⟩
  have hl' := fun z b => nonlinear_iff.2 (hl z b)
  have hT' := fun z b => linear_iff.2 (hT z b)
  have hρ : ∀ j x, T z b j x - holes (l z b) (T z b) j x = T z b j x / (1 + Real.exp (l z b j x)) := fun j x => by
    have h3 : T z b j x - T z b j x / (1 + Real.exp (l z b j x)) = holes (l z b) (T z b) j x := sub_fill _ _ _ rfl
    rw [← h3]; ring
  have hz' : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1/2) z :=
    hz.congr_of_eventuallyEq (.of_forall fun y => (pressP_isotropic hl b y).symm)
  obtain ⟨-, sec, full, -⟩ := LinesAxis.theorem_A_isotropic hl hT hJ B hw hν0 hν1 hz' hρ
  have hG := laws_lib B hμ
  obtain ⟨M, hA⟩ : ∃ M, rational.RootsConverge μ (e.conv J neg M) w (rational.target (fun j : ℕ => j)
      (fun j k => (2 * (k:ℝ) - j - 1) * 1) fun j x => T z b j x - holes (l z b) (T z b) j x) := by
    rcases hμ with rfl | ⟨M, hM, hM', rfl⟩
    · exact ⟨0, full⟩
    · exact ⟨M, (sec M hM hM').1⟩
  have hP : ∀ b z, pressure b 1 z = pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b) := fun b z =>
    (pressP_isotropic hl b z).trans (pressureP_eq _ _ _ _ _)
  refine (energy_weak_isotropic μ (N := fun n => e.r * (n+2)) (hl' z b) (hT' z b) (fun n i k => Regime.toSph (w n i k))
    (fun n i => turn neg ((B n).E i) / (n+2 : ℕ)) (fun f ε hε => ?_)
    (level_limit hJ B (Chain.eqFun_isotropic hl' hT') hP hν0 hν1 hz hG) hε).congr' ?_
  · have h4 := sphere_rational hA f hε
    rwa [e.conv_r J neg M] at h4
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [cut_rational _ _ (show 0 < δ from hδ)]

/-- **The energy from the rapidities for the anisotropies ±Δ, Δ > 1** (14_limits.tex:97-103), 𝓔(w) = 2 sinh² t/(cosh t - cos w),
t = arcosh Δ, with the distance on ℝ/2πℤ. -/
theorem energy_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hJ : J ≠ 0) {neg : Bool} (B : ∀ n, JointBasis J h' (turn neg Δ) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n))
    (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b Δ) (ν - 1/2) z) {μ : ∀ n, Measure (Spins (n+2))}
    (hμ : (μ = fun n => (B n).gibbs (turn neg b) z) ∨ ∃ M : ℕ → ℕ, (∀ n, M n ≤ n+2) ∧
      Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) ∧ μ = fun n => (B n).sector (turn neg b) z (M n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun n => μ n {i | ε < ‖((turn neg ((B n).E i) / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ x in {x : ℂ | δ ≤ ‖((x.re : ℝ) : AddCircle (2 * π))‖}, bare phiT (Real.sinh (Real.arcosh Δ)) (Real.arcosh Δ) x
        ∂((trigonometric Δ).rootMeasure (e.r * (n+2)) (w n i))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨l₀, T₀, h1, h2, -⟩ := Main.lemma_4_1_easyAxis hΔ rfl z
  obtain ⟨l, T, hl, hT, -, -⟩ := Main.family_circle hΔ rfl ⟨(h1 b).1, (h1 b).2.1⟩ ⟨(h2 b).1, (h2 b).2.1⟩
  have hl' : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b) := fun z b => by
    rw [← sCir_eq]; exact nonlinear_iff.2 (hl z b)
  have hT' : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b) := fun z b => by
    rw [← sCir_eq]; exact linear_iff.2 (hT z b)
  have hρ : ∀ j x, T z b j x - holes (l z b) (T z b) j x = T z b j x / (1 + Real.exp (l z b j x)) := fun j x => by
    have h3 : T z b j x - T z b j x / (1 + Real.exp (l z b j x)) = holes (l z b) (T z b) j x := sub_fill _ _ _ rfl
    rw [← h3]; ring
  have hz' : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1/2) z := hz.congr_of_eventuallyEq (.of_forall fun y => (pressP_easyAxis hΔ hl b y).symm)
  obtain ⟨-, sec, full, -⟩ := LinesAxis.theorem_A_easyAxis hΔ hl hT hJ B hw hν0 hν1 hz' hρ
  have hG := laws_lib B hμ
  obtain ⟨M, hA⟩ : ∃ M, (trigonometric Δ).RootsConverge μ (e.conv J neg M) w ((trigonometric Δ).target (fun j : ℕ => j)
      (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => T z b j x - holes (l z b) (T z b) j x) := by
    rcases hμ with rfl | ⟨M, hM, hM', rfl⟩
    · exact ⟨0, full⟩
    · exact ⟨M, (sec M hM hM').1⟩
  have hP : ∀ b z, pressure b Δ z = pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b) := fun b z => by
    rw [pressP_easyAxis hΔ hl b z, pressureP_eq, sCir_eq]; rfl
  refine (energy_weak_easyAxis μ (N := fun n => e.r * (n+2)) hΔ (hl' z b) (hT' z b) (fun n i => w n i)
    (fun n i => turn neg ((B n).E i) / (n+2 : ℕ)) (fun f ε hε => ?_)
    (level_limit hJ B (Chain.eqFun_easyAxis hΔ hl' hT') hP hν0 hν1 hz hG) hε).congr' ?_
  · have h4 := sphere_trigonometric (dens_easyAxis hΔ (hl z b) (hT z b) hρ).2 hA f hε
    rwa [e.conv_r J neg M] at h4
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [cut_trigonometric _ _ (show 0 < δ from hδ)]

/-- **The energy from the rapidities for the anisotropies ±cos πα, 0 < α ≤ 1/2** (14_limits.tex:97-103), rational or not,
𝓔(w) = 2 sin² t/(cosh w - cos t), t = πα; at α = q/s in lowest terms for the bases and roots of 02_spectrum.tex:197-211. -/
theorem energy_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : J ≠ 0) {neg : Bool}
    (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, Roots (B n) (w n)) (hp : ∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n))
    (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π * α))) (ν - 1/2) z)
    {μ : ∀ n, Measure (Spins (n+2))}
    (hμ : (μ = fun n => (B n).gibbs (turn neg b) z) ∨ ∃ M : ℕ → ℕ, (∀ n, M n ≤ n+2) ∧
      Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) ∧ μ = fun n => (B n).sector (turn neg b) z (M n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun n => μ n {i | ε < ‖((turn neg ((B n).E i) / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiH (Real.sin (π * α)) (π * α) x
        ∂((hyperbolic α).rootMeasure (e.r * (n+2)) (w n i))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨p, hp1, hp2⟩ := FieldZ.theorem_A h0 h1 hJ h' neg e b
  have e1 : p = pressure b (Real.cos (π * α)) := funext fun y => tendsto_nhds_unique (hp1 y) (partZ_limit hJ neg _ e b y)
  have hS := Main.equil_lib h0 h1 b z
  obtain ⟨-, H⟩ := ((hp2 ν hν0 hν1).2 z (e1 ▸ hz)).2 _ _ _ hS
  obtain ⟨-, sec, full, -⟩ := H B w hw hp
  have hG := laws_lib B hμ
  obtain ⟨M, hA⟩ : ∃ M, (hyperbolic α).RootsConverge μ (e.conv J neg M) w ((hyperbolic α).target
      (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
      fun j => rhoP α z (fun j => Plane.lE α b z j) (Plane.TE α b z) j) := by
    rcases hμ with rfl | ⟨M, hM, hM', rfl⟩
    · exact ⟨0, full⟩
    · exact ⟨M, (sec M hM hM').1⟩
  refine (energy_weak_easyPlane μ (N := fun n => e.r * (n+2)) (Plane.isLen_len h0 h1) b z (fun n i => w n i)
    (fun n i => turn neg ((B n).E i) / (n+2 : ℕ)) (fun f ε hε => ?_)
    (level_limit hJ B (Chain.eqFun_plane (Plane.isLen_len h0 h1)) (pressure_easyPlane h0 h1) hν0 hν1 hz hG) hε).congr' ?_
  · have h4 := sphere_hyperbolic hA f hε
    rwa [e.conv_r J neg M, target_list h0 h1 hS] at h4
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [cut_hyperbolic _ _ (show 0 < δ from hδ)]

/-- **The energy from the rapidities at Δ = cos πα, 1/2 < α < 1** (14_limits.tex:97-103), rational or not, for the eigenvalues
E_ψ and the roots w_i of the chain itself, 𝓔(w) = 2 sin² t/(cosh w - cos t), t = πα; if 1-α = q/s in lowest terms, the roots
iπ - w_i of the transformed chain are those of 02_spectrum.tex:197-211 at the angle 1-α. -/
theorem energy_easyPlane_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) (hJ : J ≠ 0)
    (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, Roots (neg := false) (α := α) (B n) (w n))
    (hp : ∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k))
    (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π * α))) (ν - 1/2) z)
    {μ : ∀ n, Measure (Spins (n+2))}
    (hμ : (μ = fun n => (B n).gibbs b z) ∨ ∃ M : ℕ → ℕ, (∀ n, M n ≤ n+2) ∧
      Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) ∧ μ = fun n => (B n).sector b z (M n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun n => μ n {i | ε < ‖(((B n).E i / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiH (Real.sin (π * α)) (π * α) x
        ∂((hyperbolic α).rootMeasure (e.r * (n+2)) (w n i))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have e0 : turn true (-b) = b := neg_neg b
  have e1 : pressure (-b) (Real.cos (π * (1-α))) = pressure b (Real.cos (π * α)) := funext fun y => by
    have h3 := partZ_limit (h := h') hJ true (Real.cos (π * (1-α))) e (-b) y
    rw [e0, ← large_angle α] at h3
    exact tendsto_nhds_unique h3 (partZ_limit (h := h') hJ false (Real.cos (π * α)) e b y)
  have hμ' : (μ = fun n => (recast (B n) (large_angle α)).gibbs (turn true (-b)) z) ∨ ∃ M : ℕ → ℕ, (∀ n, M n ≤ n+2) ∧
      Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) ∧
        μ = fun n => (recast (B n) (large_angle α)).sector (turn true (-b)) z (M n) := by
    simp only [recast_gibbs, recast_sector, e0]
    exact hμ
  have h3 := energy_easyPlane (α := 1-α) (by linarith) (by linarith) hJ (neg := true) (b := -b)
    (fun n => recast (B n) (large_angle α)) (w := fun n i k => mirror (w n i k)) (fun n i => (line_mirror (B n) i).1 (hw n i))
    hp hν0 hν1 (by rw [e1]; exact hz) hμ' hε
  have e2 : ∀ (δ : ℝ) (n : ℕ) (i : Spins (n+2)), ‖((turn true ((recast (B n) (large_angle α)).E i) / (n+2 : ℕ) : ℝ) : ℂ) -
      ∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiH (Real.sin (π * (1-α))) (π * (1-α)) x
        ∂((hyperbolic (1-α)).rootMeasure (e.r * (n+2)) fun k => mirror (w n i k))‖ =
      ‖(((B n).E i / (n+2 : ℕ) : ℝ) : ℂ) - ∫ x in {x : ℂ | δ ≤ |x.re|}, bare phiH (Real.sin (π * α)) (π * α) x
        ∂((hyperbolic α).rootMeasure (e.r * (n+2)) (w n i))‖ := fun δ n i => by
    rw [cut_mirror α, show turn true ((recast (B n) (large_angle α)).E i) = -(B n).E i from rfl, ← norm_neg]
    congr 1
    push_cast
    ring
  exact h3.congr fun δ => congrArg (fun u : ℕ → ℝ≥0∞ => limsup u atTop) (funext fun n =>
    congrArg (μ n) (Set.ext fun i => iff_of_eq (congrArg (fun x : ℝ => ε < x) (e2 δ n i))))
end

#print axioms energy_isotropic
#print axioms energy_easyAxis
#print axioms energy_easyPlane
#print axioms energy_easyPlane_large
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
