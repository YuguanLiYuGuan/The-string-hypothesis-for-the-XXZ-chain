import Bridge.SixChainPos
import Bridge.SixChainRun
import Bridge.SixFixedR
import Bridge.LinesAxisThm

/-!
Theorems 6.1 and 6.2 (13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7) for the actual finite chains with Δ = ±1.

`theorem_6_isotropic` holds for every joint eigenbasis ψ_i of 𝐇, N and the transfer matrices with the roots of its Baxter
polynomials (`RootsZ`), for periodic chains with a twist and open chains with two end fields, for every J ≠ 0, h and b and
0 < ν ≤ 1/2, under the Gibbs law conditioned on N = M_L for every sequence M_L/L → ν and under the full law (`Laws`).  There are
numbers c_{j,K} > 0, the same for all these laws and all sequences h_L → ∞, h_L = o(L), and strings S with:

* the assertion of Theorem A(ii), a deviation at most e^{-h_L} of all strings, and centres that are available positions
  (`posAxis`), different for strings of one length (`StrongStrings`);
* a deviation at most e^{-c_{j,K}L} of the strings of each length j on each compact interval K without 0 (`FixedWith`);
* the density ρ_j per rL of the occupied positions, and T_j of the available positions (`HasDensity`).

No premise about the infinite chain remains.  `data_isotropicC` collects the inputs of Theorem A for a chain with fixed boundary
terms, and `roots_isotropicC`, `piece_isotropicC`, `far_isotropicC`, `dens_isotropicC` are the statements of `Bridge.SixPieceR`,
`Bridge.SixFixedR` and `Bridge.SixDensity` for it.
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

/-- The available positions at Δ = 1 off 0 and those of the function Ψ of the library. -/
theorem avail_line {d : Lim.Ends} {L m : ℕ} {r : Fin m → ℂ ⊕ Unit} {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (d.h id (fun _ => 1) Complex.I L) (Qline fun k => Regime.toSph (r k)) 1 {0} F) {j : ℕ} (hj : 1 ≤ j) {x : ℝ}
    (hx : x ≠ 0) :
    (x ∈ posE rational d L (rational.Q r) j → Pos (psiRow (d.h id (fun _ => 1) Complex.I L) F 1 j) x) ∧
    (psiRow (d.h id (fun _ => 1) Complex.I L) F 1 j x ≠ 0 → Pos (psiRow (d.h id (fun _ => 1) Complex.I L) F 1 j) x →
      x ∈ posE rational d L (rational.Q r) j) := by
  have h1 : ((rational.t : ℝ) : ℂ) * Complex.I = Complex.I := by
    change ((1:ℝ):ℂ) * Complex.I = _
    rw [Complex.ofReal_one, one_mul]
  rw [Main.Qline_eq] at hF
  have h2 := axis_avail off_rational d L r (F := F) (by rw [h1]; exact hF) hj hx
  rw [h1] at h2
  exact h2

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
  (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) (C : Chains (ruleZ model_rational) ν)

/-- The fused eigenvalues of the i-th vector at Δ = 1. -/
def rowsR (L : ℕ) (s : Sector L (C.m L)) : ℕ → ℕ → ℂ → ℂ := fusedT C.e id (fun _ => 1) 1 L (C.f L s)

include hl hT hν0 hν1 hz

/-- The inputs of Theorem A at Δ = 1 for a chain with fixed boundary terms. -/
theorem data_isotropicC :
    UnitTwist C.e ∧ (∀ L i, ∃ σ : Equiv.Perm (Fin (C.e.r * C.m L)), ∀ k,
      Regime.toSph (C.r L i (σ k)) = OnePoint.map (starRingEnd ℂ) (Regime.toSph (C.r L i k))) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun L => C.law 1 b L {_i | ε ≤ |((C.e.r * C.m L : ℕ) : ℝ) / (C.e.r * L : ℕ) - ν|}) atTop (𝓝 0)) ∧
    (∀ L i, HolExt (C.e.h id (fun _ => 1) Complex.I L) (Qline fun k => Regime.toSph (C.r L i k)) 1 {0} (rowsR C L i)) ∧
    ∀ D : ℕ, 2 ≤ D → SecEst (C.law 1 b) 1 0 1 {0} (fun L => C.e.h id (fun _ => 1) Complex.I L) (rowsR C)
      (fun L => C.e.r * L) D (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (AxPass.dRat b z D) := by
  have hz' : HasDerivAt (pressure b 1) (ν - 1/2) z := by
    rw [show pressure b 1 = fun z => pressureP sLin aLin 1 b (l z b) from funext (pressP_isotropic hl b)]; exact hz
  have hF := C.ok
  have hroot : ∀ L i, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Bax.poly id (fun _ => 1) (C.q L i) C.e x =
      c * Qline (fun k => Regime.toSph (C.r L i k)) x := fun L i => by
    obtain ⟨c, h1, h2⟩ := C.root L i
    exact ⟨c, h1, fun x => (h2 x).trans (congrArg (c * ·) (congrFun (Main.Qline_eq (C.r L i)).symm x))⟩
  refine ⟨ends_unit _ _ _, fun L i => ?_, Bax.number (C.law 1 b) C.e fun ε hε => number_const C.dens _ ε hε, fun L i => ?_,
    fun D hD => ⟨estP_isotropic b (fun L => (hF L).joint) C.le (Gibbs.Bond.interior_of_limit hν0 (by linarith) C.dens) hD,
      AxPass.dRat_holomorphic b z hD, (AxPass.der_dRat (fun L => (hF L).joint) C.le hν0 (by linarith) C.dens hz' hD).2,
      fun x hx => PairAxis.im_dRat (fun b => nonlinear_iff.2 (hl z b)) (fun b => linear_iff.2 (hT z b)) hD hx b⟩⟩
  · obtain ⟨c, h1, h2⟩ := hroot L i
    exact Bax.conj_line ((hF L).solves_rat i).real h1 h2
  · obtain ⟨c, h1, h2⟩ := hroot L i
    exact ((hF L).solves_rat i).hol_line h1 h2

/-- With probability tending to one, the available positions of the strings of length j in an interval without 0 are the points
with Ψ(x) = -|Ψ(x)| for the function Ψ of the library. -/
theorem avail_isotropicC {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᶠ a : Σ L, Sector L (C.m L) in likely (C.law 1 b), ∀ x ∈ Icc x₁ x₂,
      x ∈ posE rational C.e a.1 (rational.Q (C.r a.1 a.2)) j ↔
        Pos (psiRow (C.e.h id (fun _ => 1) Complex.I a.1) (rowsR C a.1 a.2) 1 j) x := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_isotropicC hl hT hν0 hν1 hz C
  obtain ⟨τ, b₀, M, h1, -, h2⟩ := phaseOn_isotropic (C.law 1 b) (nonlinear_iff.2 (hl z b)) (linear_iff.2 (hT z b)) C.e he _ hr hν
    hF h32 h12 hx hj
  filter_upwards [h2] with a h3 x hx'
  have h4 := avail_line (hF a.1 a.2) hj (hx x hx')
  refine ⟨h4.1, h4.2 (h3.ne x ⟨?_, ?_⟩)⟩
  · rw [Complex.ofReal_re]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  · simpa using h1

/-- The density ρ_j = T_j - H_j. -/
local notation "ρ₀" => fun j x => T z b j x - holes (l z b) (T z b) j x

omit hT in
theorem premises_isotropic : z ≤ 0 ∧ HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
    (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z := by
  have hz1 : HasDerivAt (pressure b 1) (ν - 1/2) z := hz.congr_of_eventuallyEq (.of_forall fun y => pressP_isotropic hl b y)
  have hz2 := hz
  simp only [pressureP_eq] at hz2
  exact ⟨Rows.field_nonpos hν0 hν1 hz1, hz2⟩

theorem roots_isotropicC : RootsTo (C.law 1 b) (fun L => C.e.r * L) (fun L i k => posR (Regime.toSph (C.r L i k)))
    (strP volume (fun j : ℕ => j) (axisH 1) ρ₀) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_isotropicC hl hT hν0 hν1 hz C
  obtain ⟨hz0, hz2⟩ := premises_isotropic hl hν0 hν1 hz
  exact (roots_isotropic (C.law 1 b) (fun z b => nonlinear_iff.2 (hl z b)) (fun z b => linear_iff.2 (hT z b)) hz0 hz2
    C.e he _ hr hν hF h32).2

/-- The available positions of the lengths j ≥ 1. -/
def AvR (d : Lim.Ends) (L : ℕ) (x : RootList rational) (j : ℕ) : Set ℝ := {y | 1 ≤ j ∧ y ∈ posE rational d L (rational.Q x.2) j}

theorem piece_isotropicC {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {x₁ x₂ : ℝ}
    (h12 : x₁ < x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => C.law 1 b L {i | ¬ ∃ S, OnPiece volume (fun j : ℕ => j) (axisH 1) ρ₀ J (Ioo x₁ x₂) (C.e.r * L)
        (fun k => posR (Regime.toSph (C.r L i k))) (Real.exp (-h L)) δ S ∧
      (∀ s, S.c s ≠ 0 ∧ S.c s ∈ AvR C.e L (C.list L i) (S.t s)) ∧ Sep S}) atTop (𝓝 0) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_isotropicC hl hT hν0 hν1 hz C
  obtain ⟨hz0, hz2⟩ := premises_isotropic hl hν0 hν1 hz
  have h1 := piece_isotropic (C.law 1 b) (fun z b => nonlinear_iff.2 (hl z b)) (fun z b => linear_iff.2 (hT z b)) hz0 hz2 C.e he
    _ hr hν hF h32 hh hh' h12.le hx J hJ hδ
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
  obtain ⟨hz0, hz2⟩ := premises_isotropic hl hν0 hν1 hz
  obtain ⟨c, h1, h2⟩ := far_isotropic (C.law 1 b) (fun z b => nonlinear_iff.2 (hl z b)) (fun z b => linear_iff.2 (hT z b)) hz0 hz2
    C.e he _ hr hν hF h32 sqrt_scale.1 sqrt_scale.2 hi h12.le hx
  refine ⟨c, h1, fun κ hκ => ?_⟩
  obtain ⟨ε, h3, h4⟩ := h2 κ hκ
  exact ⟨ε, h3, far_pos (n := fun L _ => C.e.r * C.m L) (N := fun L => C.e.r * L)
    (η := fun L => Real.exp (-(10 * bL (√(L:ℝ)) L))) (η' := fun L => Real.exp (-c * L))
    (Pos := fun L i j x => Pos (psiRow (C.e.h id (fun _ => 1) Complex.I L) (rowsR C L i) 1 j) x)
    (Pos' := fun L i j x => x ≠ 0 ∧ x ∈ AvR C.e L (C.list L i) j)
    (fun L i j x h5 => (avail_line (hF L i) h5.2.1 h5.1).1 h5.2.2) h4⟩

theorem dens_isotropicC {j : ℕ} (hj : 1 ≤ j) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    NumLim (C.law 1 b) (fun L => C.e.r * L) (fun L i => {x ∈ Icc x₁ x₂ | x ∈ posE rational C.e L (rational.Q (C.list L i).2) j})
      (∫ x in Icc x₁ x₂, T z b j x) := by
  obtain ⟨he, hr, hν, hF, h32⟩ := data_isotropicC hl hT hν0 hν1 hz C
  refine numLim_pos ?_
    (avail_isotropic (C.law 1 b) (nonlinear_iff.2 (hl z b)) (linear_iff.2 (hT z b)) C.e he _ hr hν hF h32 hx hj)
  exact avail_isotropicC hl hT hν0 hν1 hz C h12 hx hj

end Isotropic

/-- **Theorems 6.1 and 6.2 for the finite chains with Δ = ±1** (13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7). -/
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
    (fun C hC => by rw [← hC]; exact roots_isotropicC hl hT hν0 hν1 hz C)
    (fun C hC h hh hh' x₁ x₂ h12 hx J hJ δ hδ => by
      rw [← hC]; exact piece_isotropicC hl hT hν0 hν1 hz C hh hh' h12 (fun x hx1 => (hx hx1).2) J hJ hδ)
    (fun i hi x₁ x₂ h12 hx C hC => by
      rw [hG C hC] at hx
      rw [← hC, hG C hC]; exact far_isotropicC hl hT hν0 hν1 hz C hi h12 hx)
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

#print axioms theorem_6_isotropic
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
