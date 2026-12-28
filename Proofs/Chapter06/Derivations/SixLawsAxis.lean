import AFOSixFar
import Bridge.SixChainIso
import Bridge.SixChainAxis

/-! Theorem 6.3 under Laws. Adapted from Bridge.SixChainIso and
Bridge.SixChainAxis. Both the local estimates and the mass of roots now
use Original.prob_* and the strict inequalities proved via superharmonicity. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.AF

open Main Lines LinesAxis Lim Axis Inv Seg Asg Trunc
open Raw (Dn likely)
open scoped LogQuad
open Gibbs.Bond (pressure)

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
  (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) (C : Chains (ruleZ model_rational) ν)

include hl hT hν0 hν1 hz
local notation "ρ₀" => fun j x => T z b j x - holes (l z b) (T z b) j x

theorem prob_isotropicC :
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => C.law 1 b L {ω | ε ≤
      |∫ y, f y ∂(rootM (C.e.r * L) (fun k => Regime.toSph (C.r L ω k))) - ∫ y, f y ∂(Axis.target volume 1
        (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0) := by
  have hz' : HasDerivAt (pressure b 1) (ν - 1/2) z := by
    rw [show pressure b 1 = fun z => pressureP sLin aLin 1 b (l z b) from funext (pressP_isotropic hl b)]; exact hz
  have hroot : ∀ L i, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Bax.poly id (fun _ => 1) (C.q L i) C.e x =
      c * Qline (fun k => Regime.toSph (C.r L i k)) x := fun L i => by
    obtain ⟨c, h1, h2⟩ := C.root L i
    exact ⟨c, h1, fun x => (h2 x).trans (congrArg (c * ·) (congrFun (Main.Qline_eq (C.r L i)).symm x))⟩
  exact Original.prob_isotropic (fun z b => nonlinear_iff.2 (hl z b)) (fun z b => linear_iff.2 (hT z b))
    (V := C.V) (f := C.f) (q := C.q) (per := C.d.per) (a := C.d.fst) (g := C.d.snd)
    (r := fun L i k => Regime.toSph (C.r L i k)) C.ok hroot C.le hν0 hν1 C.dens hz'

theorem roots_isotropicC : RootsTo (C.law 1 b) (fun L => C.e.r * L) (fun L i k => posR (Regime.toSph (C.r L i k)))
    (strP volume (fun j : ℕ => j) (axisH 1) ρ₀) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_isotropicC hl hT hν0 hν1 hz C
  exact (AF.roots_isotropic (b := b) (z := z) (C.law 1 b) (fun z b => nonlinear_iff.2 (hl z b)) (fun z b => linear_iff.2 (hT z b))
    C.e he _ hr hν hF h32 (AF.prob_isotropicC hl hT hν0 hν1 hz C)).2

theorem piece_isotropicC {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {x₁ x₂ : ℝ}
    (h12 : x₁ < x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => C.law 1 b L {i | ¬ ∃ S, OnPiece volume (fun j : ℕ => j) (axisH 1) ρ₀ J (Ioo x₁ x₂) (C.e.r * L)
        (fun k => posR (Regime.toSph (C.r L i k))) (Real.exp (-h L)) δ S ∧
      (∀ s, S.c s ≠ 0 ∧ S.c s ∈ AvR C.e L (C.list L i) (S.t s)) ∧ Sep S}) atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_isotropicC hl hT hν0 hν1 hz C
  have h1 := AF.piece_isotropic (b := b) (z := z) (C.law 1 b) (fun z b => nonlinear_iff.2 (hl z b)) (fun z b => linear_iff.2 (hT z b)) C.e he
    _ hr hν hF h32 (AF.prob_isotropicC hl hT hν0 hν1 hz C) hh hh' h12.le hx J hJ hδ
  refine piece_pos (n := fun L _ => C.e.r * C.m L) (N := fun L => C.e.r * L) (η := fun L => Real.exp (-h L))
    (Pos := fun L i j x => Pos (psiRow (C.e.h id (fun _ => 1) Complex.I L) (rowsR C L i) 1 j) x)
    (Pos' := fun L i j x => x ≠ 0 ∧ x ∈ AvR C.e L (C.list L i) j) (fun j hj => ?_) h1
  filter_upwards [avail_isotropicC hl hT hν0 hν1 hz C h12.le hx (hJ j hj)] with a h3 x hx1 h4
  exact ⟨hx x (Ioo_subset_Icc_self hx1), hJ j hj, (h3 x (Ioo_subset_Icc_self hx1)).2 h4⟩

theorem far_isotropicC {i₀ : ℕ} (hi : 1 ≤ i₀) {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (hx : Icc x₁ x₂ ⊆ halfR C.e \ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => C.law 1 b L {i | ¬ ∀ S,
      Fits volume (fun j : ℕ => j) (axisH 1) ρ₀ (halfR C.e) (C.e.r * L) (fun k => posR (Regime.toSph (C.r L i k))) ε S →
      S.Near (axisH 1) (halfR C.e) (fun k => posR (Regime.toSph (C.r L i k))) (Real.exp (-(10 * bL (√(L:ℝ)) L))) →
      (∀ s, S.c s ≠ 0 ∧ S.c s ∈ AvR C.e L (C.list L i) (S.t s)) → Sep S →
      ((far S (axisH 1) (fun k => posR (Regime.toSph (C.r L i k))) i₀ (Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤
        κ * (C.e.r * L : ℕ)}) atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_isotropicC hl hT hν0 hν1 hz C
  obtain ⟨c, h1, h2⟩ := AF.far_isotropic (b := b) (z := z) (C.law 1 b) (fun z b => nonlinear_iff.2 (hl z b)) (fun z b => linear_iff.2 (hT z b))
    C.e he _ hr hν hF h32 (AF.prob_isotropicC hl hT hν0 hν1 hz C) sqrt_scale.1 sqrt_scale.2 hi h12.le hx
  refine ⟨c, h1, fun κ hκ => ?_⟩
  obtain ⟨ε, h3, h4⟩ := h2 κ hκ
  exact ⟨ε, h3, far_pos (n := fun L _ => C.e.r * C.m L) (N := fun L => C.e.r * L)
    (η := fun L => Real.exp (-(10 * bL (√(L:ℝ)) L))) (η' := fun L => Real.exp (-c * L))
    (Pos := fun L i j x => Pos (psiRow (C.e.h id (fun _ => 1) Complex.I L) (rowsR C L i) 1 j) x)
    (Pos' := fun L i j x => x ≠ 0 ∧ x ∈ AvR C.e L (C.list L i) j)
    (fun L i j x h5 => (avail_line (hF L i) h5.2.1 h5.1).1 h5.2.2) h4⟩
end Isotropic

theorem theorem_6_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg 1) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit} (hw : ∀ n, RootsZ 0 rational (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x))) :
    ∃ c : ℕ → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (turn neg b) z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : ℕ => j) (e.r * (B n).minority i),
          StrongStrings rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ
            (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i))) h S ∧
          FixedWith rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) c S ∧
          ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
      ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0)
        (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i)) j) (T z b j) := by
  have hD := dens_isotropic (hl z b) (hT z b) hρ
  obtain rfl : (fun j x => T z b j x - holes (l z b) (T z b) j x) = ρ := by
    funext j x
    have h1 : T z b j x - ρ j x = holes (l z b) (T z b) j x := sub_fill _ _ _ (hρ j x)
    rw [← h1]; ring
  have hc := number_limit hJ B (hz.congr_of_eventuallyEq (.of_forall fun y => pressP_isotropic hl b y))
  have hw' : ∀ n, (ruleZ model_rational).Admits (B n) (w n) := fun n => ruleZ_admits model_rational (B n) (hw n)
  have hG : ∀ C : Chains (ruleZ model_rational) ν, C.e.r = e.r → halfR ((e.conv J neg 0).toEnds 0) = halfR C.e := fun C hC =>
    halfR_congr ((conv_ends_r J neg 0 0 e).trans hC.symm)
  have run := run_line hJ B hw' hν0.le hν1 hc (Av := AvR)
    (chart_rational (e.conv J neg 0) (fun j : ℕ => j) (axisH 1) fun j x => T z b j x - holes (l z b) (T z b) j x) hD
  obtain ⟨c, h1, h2⟩ := run
    (fun C hC => by rw [← hC]; exact AF.roots_isotropicC hl hT hν0 hν1 hz C)
    (fun C hC h hh hh' x₁ x₂ h12 hx J hJ δ hδ => by
      rw [← hC]; exact AF.piece_isotropicC hl hT hν0 hν1 hz C hh hh' h12 (fun x hx1 => (hx hx1).2) J hJ hδ)
    (fun i hi x₁ x₂ h12 hx C hC => by
      rw [hG C hC] at hx
      rw [← hC, hG C hC]; exact AF.far_isotropicC hl hT hν0 hν1 hz C hi h12 hx)
  refine ⟨c, h1, fun P hP => ⟨fun h hh hh' => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨S, h3, h4, h5⟩ := h2 P hP h hh hh'
    refine ⟨S, h3.mono fun n i j x hx => ?_, h4, h5⟩
    rw [posAxis_eq]
    exact hx.2
  · simp only [posAxis_eq]
    refine run_density hJ B hw' hν0.le hν1 hc (A := fun d L x => posE rational d L (rational.Q x.2) j)
      (fun C hC a₁ a₂ h3 h4 => ?_) P hP
    rw [← hC]
    exact dens_isotropicC hl hT hν0 hν1 hz C hj h3 fun x hx h0 =>
      ((chart_rational (e.conv J neg 0) (fun j : ℕ => j) (axisH 1) (T z b)).inner x (h4 hx)).2 h0

#print axioms AF.prob_isotropicC
#print axioms AF.theorem_6_isotropic

open Main Lines LinesAxis Lim Axis Inv Seg Asg Trunc
open Raw (Dn likely)
open scoped LogQuad
open Gibbs.Bond (pressure)

section EasyAxis
variable {Δ : ℝ}

variable (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
  (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b)) {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (ν - 1 / 2) z) (C : Chains (ruleZ (model_trigonometric hΔ)) ν)

include hΔ hl hT hν0 hν1 hz
local notation "ρ₀" => fun j x => T z b j x - holes (l z b) (T z b) j x

theorem prob_easyAxisC :
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => C.law Δ b L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (C.e.r * L) (cyl ∘ C.r L ω)) - ∫ y, f (zeta y) ∂(Axis.target volume (Real.arcosh Δ)
        (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0) := by
  have hz' : HasDerivAt (pressure b Δ) (ν - 1/2) z := by
    rw [show pressure b Δ = fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)
      from funext (pressP_easyAxis hΔ hl b)]
    exact hz
  have hroot : ∀ L i, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Bax.poly Complex.sin Complex.cos (C.q L i) C.e x = c * Qcirc (C.r L i) x :=
    fun L i => by
      obtain ⟨c, h1, h2⟩ := C.root L i
      exact ⟨c, h1, fun x => (h2 x).trans (congrArg (c * ·) (congrFun (Main.Qcirc_eq (Δ := Δ) (C.r L i)).symm x))⟩
  exact Original.prob_easyAxis hΔ (nonlinear_circ hl) (linear_circ hT)
    (V := C.V) (f := C.f) (q := C.q) (per := C.d.per) (a := C.d.fst) (g := C.d.snd)
    (r := C.r) C.ok hroot C.le hν0 hν1 C.dens hz'

theorem roots_easyAxisC : RootsTo (C.law Δ b) (fun L => C.e.r * L) (fun L i k => posC (C.r L i k))
    (strP volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) ρ₀) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  exact (AF.roots_easyAxis (b := b) (z := z) (C.law Δ b) hΔ (nonlinear_circ hl) (linear_circ hT) C.e he C.r hr hν hF h32 (AF.prob_easyAxisC hΔ hl hT hν0 hν1 hz C)).2

theorem piece_easyAxisC {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {x₁ x₂ : ℝ}
    (h12 : x₁ < x₂) (hx : 0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S, OnPiece volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) ρ₀ J
        ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) (C.e.r * L) (fun k => posC (C.r L i k)) (Real.exp (-h L)) δ S ∧
      (∀ s, InCirc (AvC Δ C.e L (C.list L i) (S.t s)) (S.c s)) ∧ Sep S}) atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  have h1 := AF.piece_easyAxis (b := b) (z := z) (C.law Δ b) hΔ (nonlinear_circ hl) (linear_circ hT) C.e he C.r hr hν hF h32 (AF.prob_easyAxisC hΔ hl hT hν0 hν1 hz C) hh hh' h12.le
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
  obtain ⟨c, h1, h2⟩ := AF.far_easyAxis (b := b) (z := z) (C.law Δ b) hΔ (nonlinear_circ hl) (linear_circ hT) C.e he C.r hr hν hF h32 (AF.prob_easyAxisC hΔ hl hT hν0 hν1 hz C)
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
end EasyAxis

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
    (fun C hC => by rw [← hC]; exact AF.roots_easyAxisC hΔ hl hT hν0 hν1 hz C)
    (fun C hC h hh hh' x₁ x₂ h12 hx _ J hJ δ hδ => by
      rw [← hC]; exact AF.piece_easyAxisC hΔ hl hT hν0 hν1 hz C hh hh' h12 hx J hJ hδ)
    (fun i hi x₁ x₂ h12 hx hx' C hC => by
      rw [hG C hC] at hx'
      rw [← hC, hG C hC]; exact AF.far_easyAxisC hΔ hl hT hν0 hν1 hz C hi h12 hx hx')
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

#print axioms AF.prob_easyAxisC
#print axioms AF.theorem_6_easyAxis

end XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
end
