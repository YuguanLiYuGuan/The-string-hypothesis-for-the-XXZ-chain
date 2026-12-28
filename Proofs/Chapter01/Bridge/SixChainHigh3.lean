import Bridge.SixChainHigh

/-!
Corollary 1.2 (cor:fraction, 01_introduction.tex, l. 90-96) and Theorem A(i), (ii) (thm:main, 01_statement.tex, l. 122-143) for
the actual finite chains and the densities 1/2 < ν < 1 of down spins (01_introduction.tex, l. 81-83).

The joint eigenbases, the roots and the laws are those of the chain itself.  The statements are those of `corollary_1_2_uniform_*`
in `Bridge.SixChainUnif` and of `theorem_A*` in `Bridge.FieldZ`, word for word, with these changes: 1/2 < ν < 1; there is exactly
one z ≥ 0 with p_z(b,z) = ν - 1/2; the integral equations, the function P and the densities are taken at the field -z ≤ 0; and
Σ_j u_j∫ρ_j = 1-ν, because the Baxter polynomials have r min(M, L-M) roots.

* `Reversed.fraction`, `Reversed.strings`: the passage from the reversed chain for both laws;
* `corollary_1_2_reversed_isotropic`, `corollary_1_2_reversed_easyAxis`, `corollary_1_2_reversed_easyPlane`,
  `corollary_1_2_reversed_easyPlane_large`: Corollary 1.2 with c_ε chosen before the joint eigenbases and the roots;
* `theorem_A_reversed_isotropic`, `theorem_A_reversed_easyAxis`, `theorem_A_reversed_easyPlane`, `theorem_A_reversed_large`:
  Theorem A(i), (ii) from the chain, b and ν alone.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines
open Gibbs.Bond (pressure)

/-! ### Both laws -/

section Both
variable {R : Regime} {J h' Δ : ℝ} {e : Boundary} {B : ∀ n, JointBasis J h' Δ e n}
  {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E} {b z ν : ℝ} {B' : ∀ n, JointBasis J h' Δ e.rvs n}
  {w' : ∀ n i, Fin (e.rvs.r * (B' n).minority i) → ℂ ⊕ R.E} (H : Reversed B w b z ν B' w') (neg : Bool) {ι : Type*} {u : ι → ℕ}
  {θ : ι → ℕ → ℝ}

include H

/-- Corollary 1.2 for the chain from Corollary 1.2 for the reversed chain at the field -z and the density 1-ν. -/
theorem Reversed.fraction {ε c : ℝ}
    (h : (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1-ν)) →
        R.FractionCovered (fun n => (B' n).sector b (-z) (M n)) (e.rvs.conv J neg M) w' u θ ε c) ∧
      R.FractionCovered (fun n => (B' n).gibbs b (-z)) (e.rvs.conv J neg 0) w' u θ ε c) :
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
        R.FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J neg M) w u θ ε c) ∧
      R.FractionCovered (fun n => (B n).gibbs b z) (e.conv J neg 0) w u θ ε c := by
  have h1 : ∀ P ∈ Laws B b z ν, ∀ M, R.FractionCovered P (e.conv J neg M) w u θ ε c := fun P hP M => by
    obtain ⟨P', hP', H1⟩ := H.apply hP u θ
    rcases hP' with ⟨M', a1, a2, rfl⟩ | rfl
    · exact (H1 (conv_rvs_r J neg M M' e)).2.1 ε c (h.1 M' a1 a2)
    · exact (H1 (conv_rvs_r J neg M 0 e)).2.1 ε c h.2
  exact ⟨fun M a1 a2 => h1 _ (.inl ⟨M, a1, a2, rfl⟩) M, h1 _ (.inr rfl) 0⟩

/-- Theorem A(i), (ii) for the chain from Theorem A(i), (ii) for the reversed chain at the field -z and the density 1-ν. -/
theorem Reversed.strings {μ : Measure ℂ} {ρ : ι → ℝ → ℝ}
    (h : (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1-ν)) →
        R.RootsConverge (fun n => (B' n).sector b (-z) (M n)) (e.rvs.conv J neg M) w' μ ∧
        ∃ S, R.StringsCover (fun n => (B' n).sector b (-z) (M n)) (e.rvs.conv J neg M) w' u θ ρ S) ∧
      R.RootsConverge (fun n => (B' n).gibbs b (-z)) (e.rvs.conv J neg 0) w' μ ∧
      ∃ S, R.StringsCover (fun n => (B' n).gibbs b (-z)) (e.rvs.conv J neg 0) w' u θ ρ S) :
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
        R.RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J neg M) w μ ∧
        ∃ S, R.StringsCover (fun n => (B n).sector b z (M n)) (e.conv J neg M) w u θ ρ S) ∧
      R.RootsConverge (fun n => (B n).gibbs b z) (e.conv J neg 0) w μ ∧
      ∃ S, R.StringsCover (fun n => (B n).gibbs b z) (e.conv J neg 0) w u θ ρ S := by
  have h1 : ∀ P ∈ Laws B b z ν, ∀ M, R.RootsConverge P (e.conv J neg M) w μ ∧
      ∃ S, R.StringsCover P (e.conv J neg M) w u θ ρ S := fun P hP M => by
    obtain ⟨P', hP', H1⟩ := H.apply hP u θ
    obtain ⟨M', h2, S', h3⟩ : ∃ M', R.RootsConverge P' (e.rvs.conv J neg M') w' μ ∧
        ∃ S, R.StringsCover P' (e.rvs.conv J neg M') w' u θ ρ S := by
      rcases hP' with ⟨M', a1, a2, rfl⟩ | rfl
      · exact ⟨M', h.1 M' a1 a2⟩
      · exact ⟨0, h.2⟩
    obtain ⟨t1, -, -, t2⟩ := H1 (conv_rvs_r J neg M M' e)
    obtain ⟨S, h4, -⟩ := t2 S'
    exact ⟨t1 μ h2, S, h4 ρ h3⟩
  exact ⟨fun M a1 a2 => h1 _ (.inl ⟨M, a1, a2, rfl⟩) M, h1 _ (.inr rfl) 0⟩

end Both

/-! ### Corollary 1.2 -/

section Fraction
open LinesAxis Plane

/-- **Corollary 1.2 for the finite chains with Δ = ±1 and the densities 1/2 < ν < 1** (01_introduction.tex, l. 90-96). -/
theorem corollary_1_2_reversed_isotropic {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} {b : ℝ} {p : ℝ → ℝ}
    (hp : ∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg 1) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 1/2 < ν) (hν1 : ν < 1) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
    (∀ n, RootsZ 0 rational (B n) (w n)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      rational.FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c) ∧
    -- the full Gibbs law
    rational.FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c := by
  obtain rfl : p = pressure b 1 := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e b z)
  obtain ⟨c, h3, h4⟩ := corollary_1_2_uniform_isotropic hJ (partZ_limit (h := h') hJ neg _ e.rvs b)
    (by linarith) (by linarith) (deriv_reversed hz) hε hε1
  refine ⟨c, h3, fun B w hw => ?_⟩
  obtain ⟨B', w', hw', H⟩ := reversed_axis hJ hν0 model_rational hz B hw
  exact H.fraction neg (h4 B' w' hw')

/-- **Corollary 1.2 for the finite chains with the anisotropies ±Δ, Δ > 1, and the densities 1/2 < ν < 1** (01_introduction.tex,
l. 90-96). -/
theorem corollary_1_2_reversed_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} {b : ℝ}
    {p : ℝ → ℝ}
    (hp : ∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg Δ) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 1/2 < ν) (hν1 : ν < 1) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (trigonometric Δ).FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c) ∧
    -- the full Gibbs law
    (trigonometric Δ).FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c := by
  obtain rfl : p = pressure b Δ := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e b z)
  obtain ⟨c, h3, h4⟩ := corollary_1_2_uniform_easyAxis hΔ hJ (partZ_limit (h := h') hJ neg _ e.rvs b)
    (by linarith) (by linarith) (deriv_reversed hz) hε hε1
  refine ⟨c, h3, fun B w hw => ?_⟩
  obtain ⟨B', w', hw', H⟩ := reversed_axis hJ hν0 (model_trigonometric hΔ) hz B hw
  exact H.fraction neg (h4 B' w' hw')

/-- **Corollary 1.2 for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not, and the densities
1/2 < ν < 1** (01_introduction.tex, l. 90-96). -/
theorem corollary_1_2_reversed_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
    {b : ℝ} {p : ℝ → ℝ} (hp : ∀ z, Tendsto (fun n : ℕ =>
      Real.log (partZ J h' (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 1/2 < ν) (hν1 : ν < 1) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n)
      (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c) ∧
    -- the full Gibbs law
    (hyperbolic α).FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c := by
  obtain rfl : p = pressure b (Real.cos (π * α)) := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e b z)
  obtain ⟨c, h3, h4⟩ := corollary_1_2_uniform_easyPlane h0 h hJ (partZ_limit (h := h') hJ neg _ e.rvs b)
    (by linarith) (by linarith) (deriv_reversed hz) hε hε1
  refine ⟨c, h3, fun B w hw hw' => ?_⟩
  obtain ⟨B', w', a1, a2, H⟩ := reversed_plane hJ hν0 h0 h hz B hw hw'
  exact H.fraction neg (h4 B' w' a1 a2)

/-- **Corollary 1.2 for the finite chains with Δ = cos πα, 1/2 < α < 1, rational or not, and the densities 1/2 < ν < 1**
(01_introduction.tex, l. 90-96), in the parameters and the rapidities of the chain itself. -/
theorem corollary_1_2_reversed_easyPlane_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary}
    {b : ℝ} {p : ℝ → ℝ} (hp : ∀ z, Tendsto (fun n : ℕ =>
      Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 1/2 < ν) (hν1 : ν < 1) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c) ∧
    -- the full Gibbs law
    (hyperbolic α).FractionCovered (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c := by
  obtain rfl : p = pressure b (Real.cos (π * α)) := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ false _ e b z)
  obtain ⟨c, h3, h4⟩ := corollary_1_2_uniform_easyPlane_large h1 h2 hJ (partZ_limit (h := h') hJ false _ e.rvs b)
    (by linarith) (by linarith) (deriv_reversed hz) hε hε1
  refine ⟨c, h3, fun B w hw hw' => ?_⟩
  obtain ⟨B', w', a1, a2, H⟩ := reversed_large hJ hν0 h1 h2 hz B hw hw'
  exact H.fraction true (h4 B' w' a1 a2)

end Fraction

/-! ### Theorem A(i), (ii) -/

section Main
open Lim Axis Inv Seg LinesAxis

/-- **Theorem A(i), (ii) for the finite chains with Δ = ±1 and the densities 1/2 < ν < 1** (01_statement.tex, l. 122-143;
01_introduction.tex, l. 81-83), from the chain, b and ν alone. -/
theorem theorem_A_reversed_isotropic {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg 1) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 1/2 < ν → ν < 1 →
    (∃! z, 0 ≤ z ∧ HasDerivAt p (ν - 1/2) z) ∧
    ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T : ℕ → ℝ → ℝ, (Class44 (-z) l ∧ Eq42 sLin 1 b l) ∧ BddRows T ∧ Eq43 sLin l T) ∧
    ∀ l T : ℕ → ℝ → ℝ, Class44 (-z) l ∧ Eq42 sLin 1 b l → BddRows T ∧ Eq43 sLin l T → p z = pressureP sLin aLin 1 b l ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
    (∀ n, RootsZ 0 rational (B n) (w n)) →
    ∀ ρ : ℕ → ℝ → ℝ, (∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) →
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) (1-ν) ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      rational.RootsConverge (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
      ∃ S, rational.StringsCover (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S) ∧
    -- the full Gibbs law
    rational.RootsConverge (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
    ∃ S, rational.StringsCover (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S := by
  obtain ⟨p, hp, h3⟩ := FieldZ.theorem_A_isotropic hJ h' neg e.rvs b
  obtain rfl : p = pressure b 1 := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e.rvs b z)
  refine ⟨_, partZ_limit hJ neg _ e b, fun ν hν0 hν1 => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (1-ν) (by linarith) (by linarith)
  refine ⟨unique_reversed h4, fun z hz => ⟨(h5 (-z) (deriv_reversed hz)).1, fun l T hl hT => ?_⟩⟩
  obtain ⟨h6, h7⟩ := (h5 (-z) (deriv_reversed hz)).2 l T hl hT
  refine ⟨(Gibbs.Bond.pressure_even b _ z).symm.trans h6, fun B w hw ρ hρ => ?_⟩
  obtain ⟨B', w', hw', H⟩ := reversed_axis hJ hν0 model_rational hz B hw
  obtain ⟨h8, h9⟩ := h7 B' w' hw' ρ hρ
  exact ⟨h8, H.strings neg h9⟩

/-- **Theorem A(i), (ii) for the finite chains with the anisotropies ±Δ, Δ > 1, and the densities 1/2 < ν < 1**
(01_statement.tex, l. 122-143; 01_introduction.tex, l. 81-83), from the chain, b and ν alone. -/
theorem theorem_A_reversed_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg Δ) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 1/2 < ν → ν < 1 →
    (∃! z, 0 ≤ z ∧ HasDerivAt p (ν - 1/2) z) ∧
    ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T : ℕ → AddCircle (2 * π) → ℝ, (Class44 (-z) l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l) ∧
      BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T) ∧
    ∀ l T : ℕ → AddCircle (2 * π) → ℝ, Class44 (-z) l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l →
    BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T →
    p z = pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) →
    ∀ ρ : ℕ → AddCircle (2 * π) → ℝ, (∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) →
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) (1-ν) ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (trigonometric Δ).RootsConverge (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
      ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S) ∧
    -- the full Gibbs law
    (trigonometric Δ).RootsConverge (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
    ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S := by
  obtain ⟨p, hp, h3⟩ := FieldZ.theorem_A_easyAxis hΔ hJ h' neg e.rvs b
  obtain rfl : p = pressure b Δ := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e.rvs b z)
  refine ⟨_, partZ_limit hJ neg _ e b, fun ν hν0 hν1 => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (1-ν) (by linarith) (by linarith)
  refine ⟨unique_reversed h4, fun z hz => ⟨(h5 (-z) (deriv_reversed hz)).1, fun l T hl hT => ?_⟩⟩
  obtain ⟨h6, h7⟩ := (h5 (-z) (deriv_reversed hz)).2 l T hl hT
  refine ⟨(Gibbs.Bond.pressure_even b _ z).symm.trans h6, fun B w hw ρ hρ => ?_⟩
  obtain ⟨B', w', hw', H⟩ := reversed_axis hJ hν0 (model_trigonometric hΔ) hz B hw
  obtain ⟨h8, h9⟩ := h7 B' w' hw' ρ hρ
  exact ⟨h8, H.strings neg h9⟩

end Main

section Plane
open Plane

/-- **Theorem A(i), (ii) for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not, and the densities
1/2 < ν < 1** (01_statement.tex, l. 122-143; 01_introduction.tex, l. 81-83), from the chain, b and ν alone. -/
theorem theorem_A_reversed_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary)
    (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ))
      atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 1/2 < ν → ν < 1 →
    (∃! z, 0 ≤ z ∧ HasDerivAt p (ν - 1/2) z) ∧
    ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T H, Equil α b (-z) l T H) ∧
    ∀ l T H : ℕ → ℝ → ℝ, Equil α b (-z) l T H → p z = pressP α b (-z) l ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
    HasSum (fun j : {j // Main.Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α (-z) l T j x) (1-ν) ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        ((hyperbolic α).target (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k)
          fun j => rhoP α (-z) l T j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α (-z) l T j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      ((hyperbolic α).target (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k)
        fun j => rhoP α (-z) l T j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α (-z) l T j) S := by
  obtain ⟨p, hp, h3⟩ := FieldZ.theorem_A h0 h hJ h' neg e.rvs b
  obtain rfl : p = pressure b (Real.cos (π * α)) := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e.rvs b z)
  refine ⟨_, partZ_limit hJ neg _ e b, fun ν hν0 hν1 => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (1-ν) (by linarith) (by linarith)
  refine ⟨unique_reversed h4, fun z hz => ⟨(h5 (-z) (deriv_reversed hz)).1, fun l T H hS => ?_⟩⟩
  obtain ⟨h6, h7⟩ := (h5 (-z) (deriv_reversed hz)).2 l T H hS
  refine ⟨(Gibbs.Bond.pressure_even b _ z).symm.trans h6, fun B w hw hw' => ?_⟩
  obtain ⟨B', w', a1, a2, H⟩ := reversed_plane hJ hν0 h0 h hz B hw hw'
  obtain ⟨h8, h9⟩ := h7 B' w' a1 a2
  exact ⟨h8, H.strings neg h9⟩

/-- **Theorem A(i), (ii) for the finite chains with Δ = cos πα, 1/2 < α < 1, rational or not, and the densities 1/2 < ν < 1**
(01_statement.tex, l. 122-143; 01_introduction.tex, l. 81-83), in the parameters and the rapidities of the chain itself. -/
theorem theorem_A_reversed_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 1/2 < ν → ν < 1 →
    (∃! z, 0 ≤ z ∧ HasDerivAt p (ν - 1/2) z) ∧
    ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T H, Equil (1-α) (-b) (-z) l T H) ∧
    ∀ l T H : ℕ → ℝ → ℝ, Equil (1-α) (-b) (-z) l T H → p z = pressP (1-α) (-b) (-z) l ∧
    ∀ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
    (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) →
    HasSum (fun j : {j // Main.Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) (-z) l T j x) (1-ν) ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        ((hyperbolic α).target (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
          fun j => rhoP (1-α) (-z) l T j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => rhoP (1-α) (-z) l T j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs b z) (e.conv J true 0) w
      ((hyperbolic α).target (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        fun j => rhoP (1-α) (-z) l T j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => rhoP (1-α) (-z) l T j) S := by
  obtain ⟨p, hp, h3⟩ := FieldZ.theorem_A_large h1 h2 hJ h' e.rvs b
  obtain rfl : p = pressure b (Real.cos (π * α)) := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ false _ e.rvs b z)
  refine ⟨_, partZ_limit hJ false _ e b, fun ν hν0 hν1 => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (1-ν) (by linarith) (by linarith)
  refine ⟨unique_reversed h4, fun z hz => ⟨(h5 (-z) (deriv_reversed hz)).1, fun l T H hS => ?_⟩⟩
  obtain ⟨h6, h7⟩ := (h5 (-z) (deriv_reversed hz)).2 l T H hS
  refine ⟨(Gibbs.Bond.pressure_even b _ z).symm.trans h6, fun B w hw hw' => ?_⟩
  obtain ⟨B', w', a1, a2, H⟩ := reversed_large hJ hν0 h1 h2 hz B hw hw'
  obtain ⟨h8, h9⟩ := h7 B' w' a1 a2
  exact ⟨h8, H.strings true h9⟩

end Plane

#print axioms corollary_1_2_reversed_isotropic
#print axioms corollary_1_2_reversed_easyAxis
#print axioms corollary_1_2_reversed_easyPlane
#print axioms corollary_1_2_reversed_easyPlane_large
#print axioms theorem_A_reversed_isotropic
#print axioms theorem_A_reversed_easyAxis
#print axioms theorem_A_reversed_easyPlane
#print axioms theorem_A_reversed_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
