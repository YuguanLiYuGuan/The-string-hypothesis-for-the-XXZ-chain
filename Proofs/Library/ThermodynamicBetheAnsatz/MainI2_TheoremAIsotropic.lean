import AnnalsGibbs.ClaudeTBAMainH2
import AnnalsGibbs.ClaudeTBAMainIb

/-!
Statement file for Theorem A(i), (ii) (thm:main, 01_statement.tex, l. 122-143) at |Δ| ≥ 1, for the two Gibbs laws of the chain.

* (1.1), (1.2), the basis ψ_i of joint eigenvectors, the full law `gibbs` and the law `sector` conditioned on N = M:
  `ClaudeTBAMainI`.  The chain has L = n+2 sites and the anisotropy `turn neg Δ` = ±Δ, Δ ≥ 1.
* The roots `w n i` of the line ψ_i, for open ends with both lifts, are those of the convention 0 ≤ Δ, M ≤ L/2 of l. 30-38, so
  their number is r min(M_i, L-M_i); at M_i = L/2 the original orientation is kept.  `Boundary.conv` gives the boundary terms in
  this convention, and (b,z) are the transformed parameters, so that (1.2) has the parameter `turn neg b` = ±b.
* The equations (4.2)-(4.4) and the pressure P of (4.8): `ClaudeTBAMainA` and `ClaudeTBAMainB`; the measures (1.3), (1.6), the
  input (3.15) and the assertions (i), (ii): `ClaudeTBAMainH`.

The facts about the finite chain that enter as hypotheses are: L⁻¹ log Z_L → P; Lemma 2.1; and (3.15) under the law conditioned
on N = M_L, for every sequence M_L/L → ν.  For the lengths with M_L > L/2 the limit (3.15) is the one for the reversed chain.
The assertions (i), (ii) contain the boundary terms only through r and the set of the centres of physical roots.  For the full law
they are therefore stated with `e.conv J neg 0`, and any other sequence in place of 0 gives the same statement.

The statements hold for every orthonormal basis of joint eigenvectors of 𝐇 and N and for every family of points `w n i` with the
stated properties.  That the basis also diagonalizes the transfer matrices, and that `w n i` are the roots of the projective
Baxter polynomial of ψ_i, for open ends with both lifts ±w (01_statement.tex, l. 56-70), is not part of the statements; it enters
only through the inputs `hw` and `h315`.

The field z with z ≤ 0 and p_z(b,z) = ν - 1/2 is given in the statements (`hz`, `hd`).  It exists and is unique by
`theorem_A_iii_isotropic` and `theorem_A_iii_easyAxis` in `ClaudeTBAMainI4`.  A density ν > 1/2, with z > 0, is the case of the
spin-reversed chain.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main
open Regime

/-- **Theorem A(i), (ii), Δ = ±1** (01_statement.tex, l. 122-143).  Let l, T solve (4.2)-(4.4) for all z, b, let 0 < ν ≤ 1/2 and
z ≤ 0 with p_z(b,z) = ν - 1/2, and ρ_j = T_j/(1 + e^{l_j}).  Then Σ_j j∫ρ_j = ν.  Under the Gibbs law conditioned on N = M_L, for
every sequence M_L/L → ν, and under the full Gibbs law at (b,z), in probability
μ_L ⟹ Σ_j Σ_{k=1}^j (x ↦ x + i(2k-j-1))_*(ρ_j dx) without loss of mass to infinity, and there are disjoint strings of the lengths
j = 1, 2, … that cover all but o(L) physical roots with maximum deviation tending to zero, whose centres of type j have the limit
density ρ_j, or 2ρ_j on x > 0 for open ends.  Inputs: `hP` is (1.2) with p = P of (4.8), `hw` is Lemma 2.1, `h315` the first
limit (3.15) with the functions I_D of (3.16) and (4.14) (`midline_isotropic`); its case D = 1 always holds
(`limit_315_isotropic` in `ClaudeTBAMainH5`). -/
theorem theorem_A_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b))
    {J h : ℝ} {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h (turn neg 1) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg 1) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressureP sLin aLin 1 b (l z b))))
    {b z ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x)))
    {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, 1 ≤ n → NormalData 1 (fun x => 2 * ∫ y, sLin (x - y) * (aLin n y - (T z b n y - ρ n y))) (I (n+1)))
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit} (hw : rational.ConjInv w)
    (h315 : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → ∀ D, 1 ≤ D →
      rational.Limit315A (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w D 0 1 (I D)) :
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
  have key : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → _ := fun M h2 h3 => by
    haveI : ∀ n, IsProbabilityMeasure ((B n).sector (turn neg b) z (M n)) := fun n => (B n).sector_prob _ _ (h2 n)
    exact theorem_A_laws_isotropic (P := fun n => (B n).sector (turn neg b) z (M n)) (e := e.conv J neg M) (w := w) hl hT hz hd hρ
      hI1 hI hw (rootNumber_sector B J neg h2 h1 h3) (h315 M h2 h3)
  have hc := (gibbs_limits hP B ((prop_4_3_isotropic hl hT hz b).2.2.1) hd).1
  have full := rootsConverge_full B hc h0.le (by linarith) (e₀ := e.conv J neg 0) fun M h2 h3 =>
    ⟨e.conv J neg M, by rw [e.conv_r, e.conv_r], (key M h2 h3).2.1⟩
  obtain ⟨M, hM1, hM0⟩ := exists_sequence h0 h1
  exact ⟨(key _ hM1 hM0).1, fun M h2 h3 => (key M h2 h3).2, full,
    strings_line (dens_isotropic (hl z b) (hT z b) hρ) full⟩

/-- **Theorem A(i), (ii), anisotropy ±Δ with Δ > 1** (01_statement.tex, l. 122-143).  The assertions and the inputs are those of
`theorem_A_isotropic` on ℂ/2πℤ, with η = i arcosh Δ, the angles θ_{j,k} = (2k-j-1) arcosh Δ, the strip |y| < arcosh Δ in (3.15)
and densities ρ_j on ℝ/2πℤ.  For open ends the physical roots have 0 < Re w < π. -/
theorem theorem_A_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b))
    {J h : ℝ} {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h (turn neg Δ) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg Δ) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))))
    {b z ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1 / 2) z)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x)))
    {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, 1 ≤ n → NormalData (Real.arcosh Δ) (fun x : ℝ => 2 * ∫ y, sCir (Real.arcosh Δ) (x - y) *
      (aCir (Real.arcosh Δ) n y - (T z b n y - ρ n y))) (I (n+1)))
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : (trigonometric Δ).ConjInv w)
    (h315 : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → ∀ D, 1 ≤ D →
      (trigonometric Δ).Limit315A (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w D 0 (Real.arcosh Δ) (I D)) :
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
  have key : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → _ := fun M h2 h3 => by
    haveI : ∀ n, IsProbabilityMeasure ((B n).sector (turn neg b) z (M n)) := fun n => (B n).sector_prob _ _ (h2 n)
    exact theorem_A_laws_easyAxis (P := fun n => (B n).sector (turn neg b) z (M n)) (e := e.conv J neg M) (w := w) hΔ hl hT hz
      hd hρ hI1 hI hw (rootNumber_sector B J neg h2 h1 h3) (h315 M h2 h3)
  have hc := (gibbs_limits hP B ((prop_4_3_easyAxis hΔ rfl hl hT hz b).2.2.1) hd).1
  have full := rootsConverge_full B hc h0.le (by linarith) (e₀ := e.conv J neg 0) fun M h2 h3 =>
    ⟨e.conv J neg M, by rw [e.conv_r, e.conv_r], (key M h2 h3).2.1⟩
  obtain ⟨M, hM1, hM0⟩ := exists_sequence h0 h1
  have hD := dens_easyAxis hΔ (hl z b) (hT z b) hρ
  exact ⟨(key _ hM1 hM0).1, fun M h2 h3 => (key M h2 h3).2, full, strings_circ hD.1 hD.2 full⟩

#print axioms theorem_A_isotropic
#print axioms theorem_A_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end
