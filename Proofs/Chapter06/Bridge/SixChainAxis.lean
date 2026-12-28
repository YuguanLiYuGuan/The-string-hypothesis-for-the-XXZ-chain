import Bridge.SixChainPos
import Bridge.SixChainRun
import Bridge.SixFixedC
import Bridge.LinesAxisThm

/-!
Theorems 6.1 and 6.2 (13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7) for the actual finite chains with |Δ| > 1.

`theorem_6_easyAxis` holds for the anisotropies ±Δ, Δ > 1, for every joint eigenbasis ψ_i of 𝐇, N and the transfer matrices with
the roots of its Baxter polynomials (`RootsZ`), for periodic chains with a twist and open chains with two end fields, for every
J ≠ 0, h and b and 0 < ν ≤ 1/2, under the Gibbs law conditioned on N = M_L for every sequence M_L/L → ν and under the full law
(`Laws`).  There are numbers c_{j,K} > 0, the same for all these laws and all sequences h_L → ∞, h_L = o(L), and strings S with:

* the assertion of Theorem A(ii), a deviation at most e^{-h_L} of all strings, and centres that are available positions
  (`posAxis`), different for strings of one length (`StrongStrings`);
* a deviation at most e^{-c_{j,K}L} of the strings of each length j on each compact interval K of the circle without 0 and π
  (`FixedWith`);
* the density ρ_j per rL of the occupied positions, and T_j of the available positions (`HasDensity`).

No premise about the infinite chain remains.  `data_easyAxisC` collects the inputs of Theorem A for a chain with fixed boundary
terms, and `roots_easyAxisC`, `piece_easyAxisC`, `far_easyAxisC`, `dens_easyAxisC` are the statements of `Bridge.SixPieceC`,
`Bridge.SixFixedC` and `Bridge.SixDensity` for it.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Lim Axis Inv Seg Asg Trunc
open Raw (Dn likely)
open scoped LogQuad
open Gibbs.Bond (pressure)

section EasyAxis
variable {Δ : ℝ}

/-- The available positions for Δ > 1 off sin x = 0 and those of the function Ψ of the library. -/
theorem avail_circ {d : Lim.Ends} {L m : ℕ} {r : Fin m → ℂ ⊕ Bool} {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (d.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc r) (Real.arcosh Δ) {x | Real.sin x = 0} F)
    {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : Real.sin x ≠ 0) :
    (x ∈ posE (trigonometric Δ) d L ((trigonometric Δ).Q r) j →
      Pos (psiRow (d.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (Real.arcosh Δ) j) x) ∧
    (psiRow (d.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (Real.arcosh Δ) j x ≠ 0 →
      Pos (psiRow (d.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (Real.arcosh Δ) j) x →
        x ∈ posE (trigonometric Δ) d L ((trigonometric Δ).Q r) j) := by
  rw [Main.Qcirc_eq (Δ := Δ)] at hF
  exact axis_avail (off_trigonometric Δ) d L r (F := F) hF hj hx

variable (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
  (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b)) {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (ν - 1 / 2) z) (C : Chains (ruleZ (model_trigonometric hΔ)) ν)

/-- The fused eigenvalues of the i-th vector for Δ > 1. -/
def rowsC (L : ℕ) (s : Sector L (C.m L)) : ℕ → ℕ → ℂ → ℂ :=
  fusedT C.e Complex.sin Complex.cos (Real.arcosh Δ) L (C.f L s)

include hl in
theorem nonlinear_circ (z b : ℝ) :
    NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b) := by
  rw [← sCir_eq]; exact nonlinear_iff.2 (hl z b)

include hT in
theorem linear_circ (z b : ℝ) : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b) := by
  rw [← sCir_eq]; exact linear_iff.2 (hT z b)

include hΔ hl hν0 hν1 hz

theorem premises_easyAxis : z ≤ 0 ∧ HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ))
    (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z := by
  have hz1 : HasDerivAt (pressure b Δ) (ν - 1/2) z :=
    hz.congr_of_eventuallyEq (.of_forall fun y => pressP_easyAxis hΔ hl b y)
  have hz2 := hz
  simp only [pressureP_eq, sCir_eq] at hz2
  exact ⟨Rows.field_nonpos hν0 hν1 hz1, hz2⟩

include hT

/-- The inputs of Theorem A for Δ > 1 for a chain with fixed boundary terms. -/
theorem data_easyAxisC :
    UnitTwist C.e ∧ (∀ L i, ∃ σ : Equiv.Perm (Fin (C.e.r * C.m L)), ∀ k, cyl (C.r L i (σ k)) = conjCyl (cyl (C.r L i k))) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun L => C.law Δ b L {_i | ε ≤ |((C.e.r * C.m L : ℕ) : ℝ) / (C.e.r * L : ℕ) - ν|}) atTop (𝓝 0)) ∧
    (∀ L i, HolExt (C.e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (C.r L i)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (rowsC hΔ C L i)) ∧
    ∀ D : ℕ, 2 ≤ D → SecEst (C.law Δ b) (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => C.e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (rowsC hΔ C) (fun L => C.e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) (AxPass.dSin hΔ b z D) := by
  have hz' : HasDerivAt (pressure b Δ) (ν - 1/2) z := by
    rw [show pressure b Δ = fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)
      from funext (pressP_easyAxis hΔ hl b)]
    exact hz
  have hF := C.ok
  have hroot : ∀ L i, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Bax.poly Complex.sin Complex.cos (C.q L i) C.e x = c * Qcirc (C.r L i) x :=
    fun L i => by
      obtain ⟨c, h1, h2⟩ := C.root L i
      exact ⟨c, h1, fun x => (h2 x).trans (congrArg (c * ·) (congrFun (Main.Qcirc_eq (Δ := Δ) (C.r L i)).symm x))⟩
  refine ⟨ends_unit _ _ _, fun L i => ?_, Bax.number (C.law Δ b) C.e fun ε hε => number_const C.dens _ ε hε, fun L i => ?_,
    fun D hD => ⟨?_, AxPass.dSin_holomorphic hΔ b z hD,
      (AxPass.der_dSin hΔ (fun L => (hF L).joint) C.le hν0 (by linarith) C.dens hz' hD).2,
      fun x hx => PairAxis.im_dSin hΔ (nonlinear_circ hl z) (linear_circ hT z) hD (ExtraAxis.half_ne hx) b⟩⟩
  · obtain ⟨c, h1, h2⟩ := hroot L i
    exact Bax.conj_circ ((hF L).solves_sin i).real h1 h2
  · obtain ⟨c, h1, h2⟩ := hroot L i
    exact ((hF L).solves_sin i).hol_circ h1 h2
  · have h6 := estP_easyAxis (Real.arcosh_pos hΔ) b (fun L => (hF L).joint) C.le
      (Gibbs.Bond.interior_of_limit hν0 (by linarith) C.dens) hD
    rwa [Real.cosh_arcosh hΔ.le] at h6

/-- With probability tending to one, the available positions of the strings of length j in an interval of (0,2π) without π are the
points with Ψ(x) = -|Ψ(x)| for the function Ψ of the library. -/
theorem avail_easyAxisC {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2 * π ∧ x ≠ π) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law Δ b), ∀ x ∈ Icc x₁ x₂,
      x ∈ posE (trigonometric Δ) C.e a.1 ((trigonometric Δ).Q (C.r a.1 a.2)) j ↔ Pos (psiRow (C.e.h Complex.sin Complex.cos
        (Real.arcosh Δ * Complex.I) a.1) (rowsC hΔ C a.1 a.2) (Real.arcosh Δ) j) x := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  obtain ⟨τ, b₀, M, h1, -, h2⟩ := phaseOn_easyAxis (C.law Δ b) hΔ (nonlinear_circ hl z b) (linear_circ hT z b) C.e he (C.r) hr hν
    hF h32 h12 hx hj
  filter_upwards [h2] with a h3 x hx'
  have h4 := avail_circ (hF a.1 a.2) hj (Har.sin_ne (hx x hx').1 (hx x hx').2.1 (hx x hx').2.2)
  refine ⟨h4.1, h4.2 (h3.ne x ⟨?_, ?_⟩)⟩
  · rw [Complex.ofReal_re]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  · simpa using h1

/-- The density ρ_j = T_j - H_j. -/
local notation "ρ₀" => fun j x => T z b j x - holes (l z b) (T z b) j x

theorem roots_easyAxisC : RootsTo (C.law Δ b) (fun L => C.e.r * L) (fun L i k => posC (C.r L i k))
    (strP volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) ρ₀) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  obtain ⟨hz0, hz2⟩ := premises_easyAxis hΔ hl hν0 hν1 hz
  exact (roots_easyAxis (C.law Δ b) hΔ (nonlinear_circ hl) (linear_circ hT) hz0 hz2 C.e he C.r hr hν hF h32).2

/-- The available positions of the lengths j ≥ 1. -/
def AvC (Δ : ℝ) (d : Lim.Ends) (L : ℕ) (x : RootList (trigonometric Δ)) (j : ℕ) : Set ℝ :=
  {y | 1 ≤ j ∧ y ∈ posE (trigonometric Δ) d L ((trigonometric Δ).Q x.2) j}

theorem piece_easyAxisC {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {x₁ x₂ : ℝ}
    (h12 : x₁ < x₂) (hx : 0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S, OnPiece volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) ρ₀ J
        ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) (C.e.r * L) (fun k => posC (C.r L i k)) (Real.exp (-h L)) δ S ∧
      (∀ s, InCirc (AvC Δ C.e L (C.list L i) (S.t s)) (S.c s)) ∧ Sep S}) atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  obtain ⟨hz0, hz2⟩ := premises_easyAxis hΔ hl hν0 hν1 hz
  have h1 := piece_easyAxis (C.law Δ b) hΔ (nonlinear_circ hl) (linear_circ hT) hz0 hz2 C.e he C.r hr hν hF h32 hh hh' h12.le
    (fun _ h => half_mem hx h) J hJ hδ
  refine piece_pos (n := fun L _ => C.e.r * C.m L) (N := fun L => C.e.r * L) (η := fun L => Real.exp (-h L))
    (Pos := fun L i j => PosC (psiRow (C.e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (rowsC hΔ C L i)
      (Real.arcosh Δ) j)) (Pos' := fun L i j => InCirc (AvC Δ C.e L (C.list L i) j)) (fun j hj => ?_) h1
  filter_upwards [avail_easyAxisC hΔ hl hT hν0 hν1 hz C h12.le (fun _ h => half_mem hx h) (hJ j hj)] with a h3
  rintro _ ⟨x, hx1, rfl⟩ ⟨y, h4, h5, h6⟩
  have h7 := half_mem hx (Ioo_subset_Icc_self hx1)
  obtain rfl := circ_inj_Ioo h4 ⟨h7.1, h7.2.1⟩ h5
  refine ⟨?_, hJ j hj, ?_⟩
  · rw [Regime.rep_eq ⟨h7.1, h7.2.1.le⟩]
    exact Har.sin_ne h7.1 h7.2.1 h7.2.2
  · rw [Regime.rep_eq ⟨h7.1, h7.2.1.le⟩]
    exact (h3 y (Ioo_subset_Icc_self hx1)).2 h6

theorem far_easyAxisC {i₀ : ℕ} (hi : 1 ≤ i₀) {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx : 0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π)
    (hG : (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC C.e) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => C.law Δ b L {i | ¬ ∀ S,
      Fits volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) ρ₀ (halfC C.e) (C.e.r * L) (fun k => posC (C.r L i k)) ε S →
      S.Near (axisH (Real.arcosh Δ)) (halfC C.e) (fun k => posC (C.r L i k)) (Real.exp (-(10 * bL (√(L:ℝ)) L))) →
      (∀ s, InCirc (AvC Δ C.e L (C.list L i) (S.t s)) (S.c s)) → Sep S →
      ((far S (axisH (Real.arcosh Δ)) (fun k => posC (C.r L i k)) i₀ ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂)
        (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (C.e.r * L : ℕ)}) atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  obtain ⟨hz0, hz2⟩ := premises_easyAxis hΔ hl hν0 hν1 hz
  obtain ⟨c, h1, h2⟩ := far_easyAxis (C.law Δ b) hΔ (nonlinear_circ hl) (linear_circ hT) hz0 hz2 C.e he C.r hr hν hF h32
    sqrt_scale.1 sqrt_scale.2 hi h12.le hx hG
  refine ⟨c, h1, fun κ hκ => ?_⟩
  obtain ⟨ε, h3, h4⟩ := h2 κ hκ
  refine ⟨ε, h3, far_pos (n := fun L _ => C.e.r * C.m L) (N := fun L => C.e.r * L)
    (η := fun L => Real.exp (-(10 * bL (√(L:ℝ)) L))) (η' := fun L => Real.exp (-c * L))
    (Pos := fun L i j => PosC (psiRow (C.e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (rowsC hΔ C L i)
      (Real.arcosh Δ) j)) (Pos' := fun L i j => InCirc (AvC Δ C.e L (C.list L i) j)) (fun L i j c h5 => ?_) h4⟩
  have h6 := Regime.rep_mem c
  refine ⟨Regime.rep c, ⟨h6.1, lt_of_le_of_ne h6.2 fun h7 => h5.1 (by rw [h7, Real.sin_two_pi])⟩, Regime.rep_coe c, ?_⟩
  exact (avail_circ (hF L i) h5.2.1 h5.1).1 h5.2.2

theorem dens_easyAxisC {j : ℕ} (hj : 1 ≤ j) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2 * π ∧ x ≠ π) :
    NumLim (C.law Δ b) (fun L => C.e.r * L)
      (fun L i => {x ∈ Icc x₁ x₂ | x ∈ posE (trigonometric Δ) C.e L ((trigonometric Δ).Q (C.list L i).2) j})
      (∫ x in Icc x₁ x₂, T z b j (x : Circ)) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  refine numLim_pos ?_
    (avail_easyAxis (C.law Δ b) hΔ (nonlinear_circ hl z b) (linear_circ hT z b) C.e he C.r hr hν hF h32 hx hj)
  exact avail_easyAxisC hΔ hl hT hν0 hν1 hz C h12 hx hj

end EasyAxis

/-- **Theorems 6.1 and 6.2 for the finite chains with the anisotropies ±Δ, Δ > 1** (13b_precision.tex, l. 5-15; 13c_distinct.tex,
l. 2-7), as `theorem_6_isotropic`, with t = arcosh Δ and densities on ℝ/2πℤ.  The centres are represented by 0 < x ≤ 2π. -/
theorem theorem_6_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg Δ) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
    (hz : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1 / 2) z)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x))) :
    ∃ c : ℕ → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (turn neg b) z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : ℕ => j) (e.r * (B n).minority i),
          StrongStrings (trigonometric Δ) P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ)
            (fun j x => ρ j x)
            (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i))) h S ∧
          FixedWith (trigonometric Δ) P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) c S ∧
          ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0) (occupiedBy S j) fun x => ρ j x) ∧
      ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0)
        (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i)) j)
        fun x => T z b j x := by
  have hD := (dens_easyAxis hΔ (hl z b) (hT z b) hρ).1
  obtain rfl : (fun j x => T z b j x - holes (l z b) (T z b) j x) = ρ := by
    funext j x
    have h1 : T z b j x - ρ j x = holes (l z b) (T z b) j x := sub_fill _ _ _ (hρ j x)
    rw [← h1]; ring
  have hc := number_limit hJ B (hz.congr_of_eventuallyEq (.of_forall fun y => pressP_easyAxis hΔ hl b y))
  have hw' : ∀ n, (ruleZ (model_trigonometric hΔ)).Admits (B n) (w n) := fun n =>
    ruleZ_admits (model_trigonometric hΔ) (B n) (hw n)
  have hG : ∀ C : Chains (ruleZ (model_trigonometric hΔ)) ν, C.e.r = e.r → halfC ((e.conv J neg 0).toEnds 0) = halfC C.e :=
    fun C hC => halfC_congr ((conv_ends_r J neg 0 0 e).trans hC.symm)
  have run := run_circle hJ B hw' hν0.le hν1 hc (Av := AvC Δ)
    (chart_trigonometric Δ (e.conv J neg 0) (fun j : ℕ => j) (axisH (Real.arcosh Δ))
      fun j x => T z b j x - holes (l z b) (T z b) j x) hD
  obtain ⟨c, h1, h2⟩ := run
    (fun C hC => by rw [← hC]; exact roots_easyAxisC hΔ hl hT hν0 hν1 hz C)
    (fun C hC h hh hh' x₁ x₂ h12 hx _ J hJ δ hδ => by
      rw [← hC]; exact piece_easyAxisC hΔ hl hT hν0 hν1 hz C hh hh' h12 hx J hJ hδ)
    (fun i hi x₁ x₂ h12 hx hx' C hC => by
      rw [hG C hC] at hx'
      rw [← hC, hG C hC]; exact far_easyAxisC hΔ hl hT hν0 hν1 hz C hi h12 hx hx')
  refine ⟨c, h1, fun P hP => ⟨fun h hh hh' => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨S, h3, h4, h5⟩ := h2 P hP h hh hh'
    refine ⟨S, h3.mono fun n i j x hx => ?_, h4, h5⟩
    rw [posAxis_eq]
    exact hx.2
  · simp only [posAxis_eq]
    refine run_density hJ B hw' hν0.le hν1 hc (A := fun d L x => posE (trigonometric Δ) d L ((trigonometric Δ).Q x.2) j)
      (T := fun x : ℝ => T z b j x) (fun C hC a₁ a₂ h3 h4 => ?_) P hP
    rw [← hC]
    refine dens_easyAxisC hΔ hl hT hν0 hν1 hz C hj h3 fun x hx => ?_
    have h5 := inner_trigonometric Δ (e.conv J neg 0) (h4 hx)
    refine ⟨h5.1, h5.2, fun h6 => ?_⟩
    exact ((chart_trigonometric Δ (e.conv J neg 0) (fun j : ℕ => j) (axisH (Real.arcosh Δ)) (T z b)).inner x (h4 hx)).2
      (Or.inr (by rw [h6]; rfl))

#print axioms theorem_6_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
