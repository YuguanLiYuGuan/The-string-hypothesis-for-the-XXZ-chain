import Bridge.LinesAxisLaw
import Bridge.LinesThm
import Bridge.ThmA
import Bridge.PairAxisResp
import Bridge.AxisSplitThm
import AnnalsGibbs.ClaudeTBAMainH2

/-!
Theorem A(i), (ii) of the statement files for the actual finite chains with |Δ| ≥ 1.

`theorem_A_isotropic` (Δ = ±1) and `theorem_A_easyAxis` (±Δ, Δ > 1) have the conclusions of `Main.theorem_A_isotropic` and
`Main.theorem_A_easyAxis` (`ClaudeTBAMainI2`): Σ_j j∫ρ_j = ν, the convergence (1.6) of the root measures and the strings with
their centres, under the Gibbs law conditioned on N = M_L for every sequence M_L/L → ν, 0 < ν ≤ 1/2, and under the full law.  They
hold for every joint eigenbasis ψ_i of 𝐇, N and the transfer matrices with the roots of its Baxter polynomials (`RootsZ`), for
periodic chains with a twist and open chains with two end fields, for every J ≠ 0, h and b.  Such bases exist (`exists_roots_*`).

No input of the infinite chain remains as a premise.  `theorem_A_isotropic_of` and `theorem_A_easyAxis_of` are the same statements
for arbitrary functions d_D, D ≥ 2, with three premises:

* `hd`: d_D is holomorphic in the strip |Im ζ| < t without the lines Re ζ = 0 (Δ = 1) or sin Re ζ = 0 (Δ > 1);
* `h314` (3.14): for all boundary terms, all sequences m_L ≤ L with m_L/L → ν and all joint eigenbases of the sectors N = m_L, the
  thermal means of |(AB' - A'B)/(2rL h_0h_D) - p_D d_D| tend to 0, uniformly on compact subsets of this set;
* `h3` (P3): Im d_D(x) = πf_D(x) on the real axis outside these lines, with the function f_D of the TBA equations.

The final statements take the thermal means d_D of the double transfer matrix (`AxPass.dRat` at Δ = 1, `AxPass.dSin` for Δ > 1),
for which `Bridge.AxisSplitThm` and `Bridge.PairAxisResp` prove the three premises.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Matrix

namespace XXZ.AnnalsGibbs.TBA.Bridge.LinesAxis
open Main Lines Lim Axis Inv Seg
open scoped LogQuad
open Gibbs.Bond (pressure)
open Inversion.Reorder.Fusion.Selection (Frame)
open Inversion.Reorder.Fusion.Ends (Values)

/-! ### The pressure -/

section Pressure
variable {b z ν : ℝ}

/-- p = P at Δ = 1 in the terms of the statement files. -/
theorem pressP_isotropic {l : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) (b z : ℝ) :
    pressure b 1 z = pressureP sLin aLin 1 b (l z b) := by
  rw [pressureP_eq]
  exact (press_eq 1 b z).symm.trans (pressure_isotropic (fun b => nonlinear_iff.2 (hl z b)) b)

/-- p = P for Δ > 1 in the terms of the statement files. -/
theorem pressP_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)) (b z : ℝ) :
    pressure b Δ z = pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b) := by
  rw [pressureP_eq, sCir_eq]
  exact (press_eq Δ b z).symm.trans
    (pressure_easyAxis hΔ (fun b => nonlinear_iff.2 (by rw [← sCir_eq]; exact hl z b)) b)

/-- Σ_{j≥1} jx_j as a sum over j ≥ 0. -/
theorem hasSum_row {x : ℕ → ℝ} (h : HasSum (fun j : ℕ => ((j:ℝ) + 1) * x (j+1)) ν) : HasSum (fun j : ℕ => (j:ℝ) * x j) ν := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] using h
end Pressure

/-! ### Δ = ±1 -/

/-- **Theorem A(i), (ii) at Δ = ±1 from (3.14) and (P3)** for arbitrary functions d_D: `hd` (holomorphic for |Im ζ| < 1,
Re ζ ≠ 0), `h314` (3.14) and `h3` (P3).  The final statement is `theorem_A_isotropic`. -/
theorem theorem_A_isotropic_of {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg 1) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit} (hw : ∀ n, RootsZ 0 rational (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x)))
    {d : ℕ → ℂ → ℂ} (hd : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D) (offLines 1 {0}))
    (h314 : ∀ {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))] {V : ∀ L, Frame L (m L)} {f : Values m} {per : Bool} {a g : ℝ},
      (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) → (∀ L, m L ≤ L) → Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν) →
      ∀ D : ℕ, 2 ≤ D → EstDer (gibbsD 1 per a g V b) 1 0 1 {0} (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
        (fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) D (fun L => (ends per a g).r * L) (d D))
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x : ℝ, x ≠ 0 → (d D x).im = π * lineModel.fAx (holes (l z b) (T z b)) (D-1) x) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      rational.RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
      ∃ S, rational.StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S) ∧
    -- the full Gibbs law
    rational.RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
    ∃ S, rational.StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S := by
  have hl' := fun z b => nonlinear_iff.2 (hl z b)
  have hT' := fun z b => linear_iff.2 (hT z b)
  have hz1 : HasDerivAt (pressure b 1) (ν - 1/2) z := hz.congr_of_eventuallyEq (.of_forall fun y => pressP_isotropic hl b y)
  have hz2 := hz
  simp only [pressureP_eq] at hz2
  have hz0 : z ≤ 0 := Rows.field_nonpos hν0 hν1 hz1
  have hD := dens_isotropic (hl z b) (hT z b) hρ
  have eρ : (fun j x => T z b j x - holes (l z b) (T z b) j x) = ρ := by
    funext j x
    have h1 : T z b j x - ρ j x = holes (l z b) (T z b) j x := sub_fill _ _ _ (hρ j x)
    rw [← h1]; ring
  have key : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      rational.RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) := fun M h2 h2' => by
    refine Regime.roots_line hD fun φ ε hε => (tendsto_add_atTop_iff_nat 2).1 ?_
    rw [e.conv_r J neg M]
    refine sector_tendstoZ model_rational hJ B hw hν1 h2 h2' z
      (fun L {k} (r : Fin k → ℂ ⊕ Unit) => ε ≤ |∫ p, φ p ∂(rootM (e.r * L) fun i => Regime.toSph (r i)) -
        ∫ p, φ p ∂(target volume 1 ρ (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|) ?_
    intro d' hr m _ V f q hF hm hn r hr'
    have h4 := (Bax.thmA_isotropic (M := fun L _ => m L) (gibbsD 1 d'.per d'.fst d'.snd V b) hl' hT' hz0 hz2
      (ends_unit _ _ _) (fun L i => (hF L).solves_rat i) (fun ε hε => number_const hn _ ε hε)
      (fun D hD => ⟨estP_isotropic b (fun L => (hF L).joint) hm (Gibbs.Bond.interior_of_limit hν0 (by linarith) hn) hD, hd D hD,
        h314 (fun L => (hF L).joint) hm hn D hD, h3 D hD⟩) (fun L i k => Regime.toSph (r L i k)) fun L i => by
        obtain ⟨C, hC, h5⟩ := hr' L i
        exact ⟨C, hC, fun x => (h5 x).trans (congrArg (C * ·) (congrFun (Main.Qline_eq (r L i)).symm x))⟩).1.2.2.2 φ hε
    rw [eρ] at h4
    rw [← hr]
    exact h4
  have full := rootsConverge_full B (number_limit hJ B hz1) hν0.le (by linarith) (e₀ := e.conv J neg 0) fun M h2 h2' =>
    ⟨e.conv J neg M, by rw [e.conv_r, e.conv_r], key M h2 h2'⟩
  have hs : HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν := by
    refine hasSum_row ?_
    rw [← eρ]
    exact ((Main.field_isotropic hl hT b hν0 hν1).2 z hz0 hz).1
  exact ⟨hs, fun M h2 h2' => ⟨key M h2 h2', Regime.strings_line hD (key M h2 h2')⟩, full, Regime.strings_line hD full⟩

/-! ### Δ > 1 and Δ < -1 -/

/-- **Theorem A(i), (ii) at ±Δ, Δ > 1, from (3.14) and (P3)** for arbitrary functions d_D, with the weight 𝗌 = sin, η = it,
t = arcosh Δ: `hd` (holomorphic for |Im ζ| < t, sin Re ζ ≠ 0), `h314` (3.14) and `h3` (P3).  The final statement is
`theorem_A_easyAxis`. -/
theorem theorem_A_easyAxis_of {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg Δ) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
    (hz : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1 / 2) z)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x)))
    {d : ℕ → ℂ → ℂ} (hd : ∀ D : ℕ, 2 ≤ D → DifferentiableOn ℂ (d D) (offLines (Real.arcosh Δ) {x | Real.sin x = 0}))
    (h314 : ∀ {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))] {V : ∀ L, Frame L (m L)} {f : Values m} {per : Bool} {a g : ℝ},
      (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) → (∀ L, m L ≤ L) →
      Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν) → ∀ D : ℕ, 2 ≤ D →
      EstDer (gibbsD Δ per a g V b) (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
        (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) D (fun L => (ends per a g).r * L)
        (d D))
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x : ℝ, Real.sin x ≠ 0 →
      (d D x).im = π * (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (trigonometric Δ).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
      ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S) ∧
    -- the full Gibbs law
    (trigonometric Δ).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
    ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S := by
  have hl' : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b) := fun z b => by
    rw [← sCir_eq]; exact nonlinear_iff.2 (hl z b)
  have hT' : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b) := fun z b => by
    rw [← sCir_eq]; exact linear_iff.2 (hT z b)
  have hz1 : HasDerivAt (pressure b Δ) (ν - 1/2) z :=
    hz.congr_of_eventuallyEq (.of_forall fun y => pressP_easyAxis hΔ hl b y)
  have hz2 := hz
  simp only [pressureP_eq, sCir_eq] at hz2
  have hz0 : z ≤ 0 := Rows.field_nonpos hν0 hν1 hz1
  have hD := dens_easyAxis hΔ (hl z b) (hT z b) hρ
  have eρ : (fun j x => T z b j x - holes (l z b) (T z b) j x) = ρ := by
    funext j x
    have h1 : T z b j x - ρ j x = holes (l z b) (T z b) j x := sub_fill _ _ _ (hρ j x)
    rw [← h1]; ring
  have key : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (trigonometric Δ).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) :=
      fun M h2 h2' => by
    have : ∀ n, IsProbabilityMeasure ((B n).sector (turn neg b) z (M n)) := fun n => (B n).sector_prob _ _ (h2 n)
    refine Main.roots_axis hD.1 hD.2 fun φ ε hε => (tendsto_add_atTop_iff_nat 2).1 ?_
    rw [e.conv_r J neg M]
    refine sector_tendstoZ (model_trigonometric hΔ) hJ B hw hν1 h2 h2' z
      (fun L {k} (r : Fin k → ℂ ⊕ Bool) => ε ≤ |∫ q, φ (zeta q) ∂(rootM (e.r * L) (cyl ∘ r)) -
        ∫ q, φ (zeta q) ∂(Axis.target volume (Real.arcosh Δ) ρ (fun x v => (Sum.inl (x, v) : Cyl)))|) ?_
    intro d' hr m _ V f q hF hm hn r hr'
    have h4 := (Bax.thmA_easyAxis (M := fun L _ => m L) (gibbsD Δ d'.per d'.fst d'.snd V b) hΔ hl' hT' hz0 hz2
      (ends_unit _ _ _) (fun L i => (hF L).solves_sin i) (fun ε hε => number_const hn _ ε hε)
      (fun D hD => ⟨by
          have h6 := estP_easyAxis (Real.arcosh_pos hΔ) b (fun L => (hF L).joint) hm
            (Gibbs.Bond.interior_of_limit hν0 (by linarith) hn) hD
          rwa [Real.cosh_arcosh hΔ.le] at h6, hd D hD, h314 (fun L => (hF L).joint) hm hn D hD, h3 D hD⟩) r fun L i => by
        obtain ⟨C, hC, h5⟩ := hr' L i
        exact ⟨C, hC, fun x => (h5 x).trans (congrArg (C * ·) (congrFun (Main.Qcirc_eq (Δ := Δ) (r L i)).symm x))⟩).1.2.2.2 φ hε
    rw [eρ] at h4
    rw [← hr]
    exact h4
  have full := rootsConverge_full B (number_limit hJ B hz1) hν0.le (by linarith) (e₀ := e.conv J neg 0) fun M h2 h2' =>
    ⟨e.conv J neg M, by rw [e.conv_r, e.conv_r], key M h2 h2'⟩
  have hs : HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν := by
    refine hasSum_row ?_
    rw [← eρ]
    exact ((Main.field_easyAxis hΔ rfl hl hT b hν0 hν1).2 z hz0 hz).1
  exact ⟨hs, fun M h2 h2' => ⟨key M h2 h2', Regime.strings_circ hD.1 hD.2 (key M h2 h2')⟩, full,
    Regime.strings_circ hD.1 hD.2 full⟩

/-! ### The final statements -/

/-- **Theorem A(i), (ii) for the finite chains with Δ = ±1** (01_statement.tex, l. 122-143): for every joint eigenbasis ψ_i of 𝐇,
N and the transfer matrices with the roots w_i of the Baxter polynomials (`RootsZ`), every real b and 0 < ν ≤ 1/2, where z is the
point with P_z(b,z) = ν - 1/2. -/
theorem theorem_A_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg 1) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit} (hw : ∀ n, RootsZ 0 rational (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x))) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      rational.RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
      ∃ S, rational.StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S) ∧
    -- the full Gibbs law
    rational.RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
    ∃ S, rational.StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S := by
  have hz' : HasDerivAt (pressure b 1) (ν - 1/2) z := by
    rw [show pressure b 1 = fun z => pressureP sLin aLin 1 b (l z b) from funext (pressP_isotropic hl b)]; exact hz
  exact theorem_A_isotropic_of hl hT hJ B hw hν0 hν1 hz hρ (fun D hD => AxPass.dRat_holomorphic b z hD)
    (fun h hm hn D hD => (AxPass.der_dRat h hm hν0 (by linarith) hn hz' hD).2) fun _ hD _ hx =>
      PairAxis.im_dRat (fun b => nonlinear_iff.2 (hl z b)) (fun b => linear_iff.2 (hT z b)) hD hx b

/-- **Theorem A(i), (ii) for the finite chains with the anisotropies ±Δ, Δ > 1** (01_statement.tex, l. 122-143), as
`theorem_A_isotropic`, with the weight 𝗌 = sin, η = it, t = arcosh Δ, rapidities in ℂ/2πℤ and densities on ℝ/2πℤ. -/
theorem theorem_A_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg Δ) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
    (hz : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1 / 2) z)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x))) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (trigonometric Δ).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
      ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S) ∧
    -- the full Gibbs law
    (trigonometric Δ).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
    ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S := by
  have hz' : HasDerivAt (pressure b Δ) (ν - 1/2) z := by
    rw [show pressure b Δ = fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)
      from funext (pressP_easyAxis hΔ hl b)]
    exact hz
  exact theorem_A_easyAxis_of hΔ hl hT hJ B hw hν0 hν1 hz hρ (fun D hD => AxPass.dSin_holomorphic hΔ b z hD)
    (fun h hm hn D hD => (AxPass.der_dSin hΔ h hm hν0 (by linarith) hn hz' hD).2) fun _ hD _ hx =>
      PairAxis.im_dSin hΔ (fun b => by rw [← sCir_eq]; exact nonlinear_iff.2 (hl z b))
        (fun b => by rw [← sCir_eq]; exact linear_iff.2 (hT z b)) hD (ExtraAxis.half_ne hx) b

/-! ### Existence of the bases and the roots -/

/-- **Lemma 2.1 for the chain, Δ = ±1**: for all lengths and boundary terms there are joint eigenbases with roots. -/
theorem exists_roots_isotropic {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) :
    ∃ (B : ∀ n, JointBasis J h' (turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
      ∀ n, RootsZ 0 rational (B n) (w n) := by
  choose B w hw using fun n => exists_basisZ model_rational hJ h' neg e n
  exact ⟨B, w, hw⟩

/-- **Lemma 2.1 for the chain, anisotropy ±Δ, Δ > 1**: for all lengths and boundary terms there are joint eigenbases with
roots. -/
theorem exists_roots_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) :
    ∃ (B : ∀ n, JointBasis J h' (turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
      ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n) := by
  choose B w hw using fun n => exists_basisZ (model_trigonometric hΔ) hJ h' neg e n
  exact ⟨B, w, hw⟩

/-- **Every joint eigenbasis at Δ = 1 has roots**: if the ψ_i are eigenvectors of the transfer matrices (eq:tau) with 𝗌(u) = u,
η = i, there are roots in the sense of `RootsZ`. -/
theorem roots_own_isotropic {J h' : ℝ} {e : Boundary} {n : ℕ} (B : JointBasis J h' 1 e n)
    (h : ∀ i, ∃ f : ℂ → ℂ, ∀ u, tauZ 0 (Complex.I * (1:ℝ)) (n+2) u (e.unit J) *ᵥ B.ψ i = f u • B.ψ i) :
    ∃ r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Unit, RootsZ 0 rational (neg := false) (Δ := 1) B r :=
  roots_existZ model_rational (neg := false) B fun i => by
    obtain ⟨f, hf⟩ := h i
    exact tau_turnedZ (Ω := 0) (basis_supp B i) J false (fun h => (Bool.false_ne_true h).elim) e rfl hf

/-- **Every joint eigenbasis at ±Δ, Δ > 1, has roots**: if the ψ_i are eigenvectors of the transfer matrices (eq:tau) of the
chain itself, with 𝗌 = sin and η = it for the anisotropy Δ = cosh t, η = π - it for -Δ, there are roots in the sense of `RootsZ`
for the transformed chain of 01_statement.tex, l. 30-39. -/
theorem roots_own_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J h' : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}
    (B : JointBasis J h' (turn neg Δ) e n) (h : ∀ i, ∃ f : ℂ → ℂ, ∀ u, tauZ Complex.I
      (if neg then π - Complex.I * Real.arcosh Δ else Complex.I * Real.arcosh Δ) (n+2) u (e.unit J) *ᵥ B.ψ i = f u • B.ψ i) :
    ∃ r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool, RootsZ Complex.I (trigonometric Δ) B r :=
  roots_existZ (model_trigonometric hΔ) B fun i => by
    obtain ⟨f, hf⟩ := h i
    exact tau_turnedZ (basis_supp B i) J neg (fun _ => Q.Generic.ABA.Limit.Negative.trigonometric) e rfl hf

#print axioms theorem_A_isotropic_of
#print axioms theorem_A_easyAxis_of
#print axioms theorem_A_isotropic
#print axioms theorem_A_easyAxis
#print axioms exists_roots_isotropic
#print axioms exists_roots_easyAxis
#print axioms roots_own_isotropic
#print axioms roots_own_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.LinesAxis
end
