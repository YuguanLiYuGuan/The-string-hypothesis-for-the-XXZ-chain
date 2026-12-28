import Bridge.SixChainHigh

/-!
Theorems 6.1 and 6.2 (thm:strong, 13b_precision.tex, l. 5-14; thm:fixed, 13c_distinct.tex, l. 2-7) for the actual finite chains
and the densities 1/2 < ν < 1 of down spins (01_introduction.tex, l. 81-83; 01_statement.tex, l. 30-32 and 126-129).

The joint eigenbases, the roots and the laws are those of the chain itself; no spins are reversed in the statements.  They are
the statements of `theorem_6_uniform_*` in `Bridge.SixChainUnif3`, word for word, with three changes:

* 1/2 < ν < 1 instead of 0 < ν ≤ 1/2;
* there is exactly one z ≥ 0 with p_z(b,z) = ν - 1/2;
* the integral equations, the function P and the densities are taken at the field -z ≤ 0, which belongs to the density 1-ν of the
  minority spins.

The strings S and the exponents c refer, as before, to the min(M_i, L-M_i) roots of the Baxter polynomials.  The proofs apply
`theorem_6_uniform_*` to the chain with the reversed boundary terms, and `Reversed.apply` to its conclusions.

* `theorem_6_reversed_isotropic`: Δ = ±1;
* `theorem_6_reversed_easyAxis`: ±Δ, Δ > 1;
* `theorem_6_reversed_easyPlane`: ±cos πα, 0 < α ≤ 1/2, rational or not, in the transformed convention;
* `theorem_6_reversed_large`: Δ = cos πα, 1/2 < α < 1, rational or not, in the parameters and the rapidities of the chain itself.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines
open Gibbs.Bond (pressure)

/-! ### |Δ| ≥ 1 -/

section Axis
open Lim Axis Inv Seg LinesAxis Asg Trunc

/-- **Theorems 6.1 and 6.2 for the finite chains with Δ = ±1 and the densities 1/2 < ν < 1** (13b_precision.tex, l. 5-14;
13c_distinct.tex, l. 2-7; 01_introduction.tex, l. 81-83). -/
theorem theorem_6_reversed_isotropic {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg 1) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 1/2 < ν → ν < 1 → (∃! z, 0 ≤ z ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T : ℕ → ℝ → ℝ, (Class44 (-z) l ∧ Eq42 sLin 1 b l) ∧ BddRows T ∧ Eq43 sLin l T) ∧
    ∀ l T : ℕ → ℝ → ℝ, Class44 (-z) l ∧ Eq42 sLin 1 b l → BddRows T ∧ Eq43 sLin l T → p z = pressureP sLin aLin 1 b l ∧
    ∀ ρ : ℕ → ℝ → ℝ, (∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) →
    -- the exponents, before the joint eigenbases and the roots
    ∃ c : ℕ → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
    (∀ n, RootsZ 0 rational (B n) (w n)) → ∀ P ∈ Laws B (Main.turn neg b) z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : ℕ => j) (e.r * (B n).minority i),
          StrongStrings rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ
            (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i))) h S ∧
          FixedWith rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) c S ∧
          ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
      ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0)
        (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i)) j) (T j) := by
  obtain ⟨p, hp, h1⟩ := theorem_6_uniform_isotropic hJ h' neg e.rvs b
  obtain rfl : p = pressure b 1 := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg 1 e.rvs b z)
  refine ⟨_, partZ_limit hJ neg 1 e b, fun ν hν0 hν1 => ?_⟩
  obtain ⟨h2, h3⟩ := h1 (1-ν) (by linarith) (by linarith)
  refine ⟨unique_reversed h2, fun z hz => ⟨(h3 (-z) (deriv_reversed hz)).1, fun l T hl hT => ?_⟩⟩
  obtain ⟨h4, h5⟩ := (h3 (-z) (deriv_reversed hz)).2 l T hl hT
  refine ⟨(Gibbs.Bond.pressure_even b 1 z).symm.trans h4, fun ρ hρ => ?_⟩
  obtain ⟨c, h6, h7⟩ := h5 ρ hρ
  refine ⟨c, h6, fun B w hw P hP => ?_⟩
  obtain ⟨B', w', hw', H⟩ := reversed_axis hJ hν0 model_rational hz B hw
  obtain ⟨P', hP', H1⟩ := H.apply hP (fun j : ℕ => j) fun j k => (2 * (k:ℝ) - j - 1) * 1
  obtain ⟨-, -, t1, t2⟩ := H1 (conv_rvs_r J neg 0 0 e)
  obtain ⟨h8, h9⟩ := h7 B' w' hw' P' hP'
  refine ⟨fun h hh hh' => ?_, fun j hj => t1 _ _ _ (fun n i hi => H.axis_pos neg n i hi j) (h9 j hj)⟩
  obtain ⟨S', a1, a2, a3⟩ := h8 h hh hh'
  obtain ⟨S, -, b1, b2, -, b3⟩ := t2 S'
  exact ⟨S, b1 _ _ _ _ (fun n i hi => funext fun j => H.axis_pos neg n i hi j) a1, b2 c a2, fun j hj => b3 j _ (a3 j hj)⟩

/-- **Theorems 6.1 and 6.2 for the finite chains with the anisotropies ±Δ, Δ > 1, and the densities 1/2 < ν < 1**
(13b_precision.tex, l. 5-14; 13c_distinct.tex, l. 2-7; 01_introduction.tex, l. 81-83). -/
theorem theorem_6_reversed_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg Δ) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 1/2 < ν → ν < 1 → (∃! z, 0 ≤ z ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T : ℕ → AddCircle (2 * π) → ℝ, (Class44 (-z) l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l) ∧
      BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T) ∧
    ∀ l T : ℕ → AddCircle (2 * π) → ℝ, Class44 (-z) l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l →
    BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T →
    p z = pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l ∧
    ∀ ρ : ℕ → AddCircle (2 * π) → ℝ, (∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) →
    -- the exponents, before the joint eigenbases and the roots
    ∃ c : ℕ → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) → ∀ P ∈ Laws B (Main.turn neg b) z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : ℕ => j) (e.r * (B n).minority i),
          StrongStrings (trigonometric Δ) P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ)
            (fun j x => ρ j x)
            (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i))) h S ∧
          FixedWith (trigonometric Δ) P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) c S ∧
          ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0) (occupiedBy S j) fun x => ρ j x) ∧
      ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0)
        (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i)) j)
        fun x => T j x := by
  obtain ⟨p, hp, h1⟩ := theorem_6_uniform_easyAxis hΔ hJ h' neg e.rvs b
  obtain rfl : p = pressure b Δ := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg Δ e.rvs b z)
  refine ⟨_, partZ_limit hJ neg Δ e b, fun ν hν0 hν1 => ?_⟩
  obtain ⟨h2, h3⟩ := h1 (1-ν) (by linarith) (by linarith)
  refine ⟨unique_reversed h2, fun z hz => ⟨(h3 (-z) (deriv_reversed hz)).1, fun l T hl hT => ?_⟩⟩
  obtain ⟨h4, h5⟩ := (h3 (-z) (deriv_reversed hz)).2 l T hl hT
  refine ⟨(Gibbs.Bond.pressure_even b Δ z).symm.trans h4, fun ρ hρ => ?_⟩
  obtain ⟨c, h6, h7⟩ := h5 ρ hρ
  refine ⟨c, h6, fun B w hw P hP => ?_⟩
  obtain ⟨B', w', hw', H⟩ := reversed_axis hJ hν0 (model_trigonometric hΔ) hz B hw
  obtain ⟨P', hP', H1⟩ := H.apply hP (fun j : ℕ => j) fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ
  obtain ⟨-, -, t1, t2⟩ := H1 (conv_rvs_r J neg 0 0 e)
  obtain ⟨h8, h9⟩ := h7 B' w' hw' P' hP'
  refine ⟨fun h hh hh' => ?_, fun j hj => t1 _ _ _ (fun n i hi => H.axis_pos neg n i hi j) (h9 j hj)⟩
  obtain ⟨S', a1, a2, a3⟩ := h8 h hh hh'
  obtain ⟨S, -, b1, b2, -, b3⟩ := t2 S'
  exact ⟨S, b1 _ _ _ _ (fun n i hi => funext fun j => H.axis_pos neg n i hi j) a1, b2 c a2, fun j hj => b3 j _ (a3 j hj)⟩

end Axis

/-! ### |Δ| < 1 -/

section Plane
open Asg Trunc Plane LinesAxis

/-- **Theorems 6.1 and 6.2 for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not, and the densities
1/2 < ν < 1** (13b_precision.tex, l. 5-14; 13c_distinct.tex, l. 2-7; 01_introduction.tex, l. 81-83).  At α = q/s the roots of the
given bases are those of the prescription 02_spectrum.tex, l. 197-211, as for ν ≤ 1/2. -/
theorem theorem_6_reversed_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary)
    (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ))
      atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 1/2 < ν → ν < 1 → (∃! z, 0 ≤ z ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T H, Equil α b (-z) l T H) ∧ ∀ l T H : ℕ → ℝ → ℝ, Equil α b (-z) l T H → p z = pressP α b (-z) l ∧
    -- the exponents, before the joint eigenbases and the roots
    ∃ (c : {j // Main.Listed α j} → ℝ → ℝ → ℝ) (c' : ℝ → ℝ → ℝ), (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ (∀ a₁ a₂, 0 < c' a₁ a₂) ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
    ∀ P ∈ Laws B (Main.turn neg b) z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed α j} => (entry α j).u) (e.r * (B n).minority i),
          StrongStrings (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) (fun j => rhoP α (-z) l T j)
            (fun n i j => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
              (e.r * (B n).minority i) j) h S ∧
          (Irrational α → FixedWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) c S) ∧
          (¬ Irrational α → ExpWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) c' S) ∧
          ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (rhoP α (-z) l T j)) ∧
      ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
        (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
        (totP α T j) := by
  obtain ⟨p, hp, h1⟩ := theorem_6_uniform_easyPlane h0 h hJ h' neg e.rvs b
  obtain rfl : p = pressure b (Real.cos (π * α)) :=
    funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e.rvs b z)
  refine ⟨_, partZ_limit hJ neg _ e b, fun ν hν0 hν1 => ?_⟩
  obtain ⟨h2, h3⟩ := h1 (1-ν) (by linarith) (by linarith)
  refine ⟨unique_reversed h2, fun z hz => ⟨(h3 (-z) (deriv_reversed hz)).1, fun l T H hS => ?_⟩⟩
  obtain ⟨h4, c, c', h5, h6, h7⟩ := (h3 (-z) (deriv_reversed hz)).2 l T H hS
  refine ⟨(Gibbs.Bond.pressure_even b _ z).symm.trans h4, c, c', h5, h6, fun B w hw hw' P hP => ?_⟩
  obtain ⟨B', w', a1, a2, H⟩ := reversed_plane hJ hν0 h0 h hz B hw hw'
  obtain ⟨P', hP', H1⟩ := H.apply hP (fun j : {j // Main.Listed α j} => (entry α j).u) fun j k => theta α j k
  obtain ⟨-, -, t1, t2⟩ := H1 (conv_rvs_r J neg 0 0 e)
  obtain ⟨h8, h9⟩ := h7 B' w' a1 a2 P' hP'
  refine ⟨fun h hh hh' => ?_, fun j => t1 _ _ _ (fun n i hi => H.plane_pos neg n i hi j) (h9 j)⟩
  obtain ⟨S', b1, b2, b3, b4⟩ := h8 h hh hh'
  obtain ⟨S, -, c1, c2, c3, c4⟩ := t2 S'
  exact ⟨S, c1 _ _ _ _ (fun n i hi => funext fun j => H.plane_pos neg n i hi j) b1, fun hi => c2 c (b2 hi),
    fun hi => c3 c' (b3 hi), fun j => c4 j _ (b4 j)⟩

/-- **Theorems 6.1 and 6.2 for the finite chains with Δ = cos πα, 1/2 < α < 1, rational or not, and the densities 1/2 < ν < 1**
(13b_precision.tex, l. 5-14; 13c_distinct.tex, l. 2-7; 01_introduction.tex, l. 81-83), in the parameters and the rapidities of
the chain itself. -/
theorem theorem_6_reversed_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 1/2 < ν → ν < 1 → (∃! z, 0 ≤ z ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T H, Equil (1-α) (-b) (-z) l T H) ∧ ∀ l T H : ℕ → ℝ → ℝ, Equil (1-α) (-b) (-z) l T H → p z = pressP (1-α) (-b) (-z) l ∧
    -- the exponents, before the joint eigenbases and the roots
    ∃ (c : {j // Main.Listed (1-α) j} → ℝ → ℝ → ℝ) (c' : ℝ → ℝ → ℝ), (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ (∀ a₁ a₂, 0 < c' a₁ a₂) ∧
    ∀ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
    (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) → ∀ P ∈ Laws B b z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed (1-α) j} => lenR α j) (e.r * (B n).minority i),
          StrongStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) (fun j => rhoP (1-α) (-z) l T j)
            (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
              (e.r * (B n).minority i) j) h S ∧
          (Irrational α → FixedWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) c S) ∧
          (¬ Irrational α → ExpWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) c' S) ∧
          ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) (-z) l T j)) ∧
      ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
        (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
        (totP (1-α) T j) := by
  obtain ⟨p, hp, h3⟩ := theorem_6_uniform_large h1 h2 hJ h' e.rvs b
  obtain rfl : p = pressure b (Real.cos (π * α)) :=
    funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ false _ e.rvs b z)
  refine ⟨_, partZ_limit hJ false _ e b, fun ν hν0 hν1 => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (1-ν) (by linarith) (by linarith)
  refine ⟨unique_reversed h4, fun z hz => ⟨(h5 (-z) (deriv_reversed hz)).1, fun l T H hS => ?_⟩⟩
  obtain ⟨h6, c, c', h7, h8, h9⟩ := (h5 (-z) (deriv_reversed hz)).2 l T H hS
  refine ⟨(Gibbs.Bond.pressure_even b _ z).symm.trans h6, c, c', h7, h8, fun B w hw hw' P hP => ?_⟩
  obtain ⟨B', w', a1, a2, H⟩ := reversed_large hJ hν0 h1 h2 hz B hw hw'
  obtain ⟨P', hP', H1⟩ := H.apply hP (fun j : {j // Main.Listed (1-α) j} => lenR α j) fun j k => thetaR α j k
  obtain ⟨-, -, t1, t2⟩ := H1 (conv_rvs_r J true 0 0 e)
  obtain ⟨a3, a4⟩ := h9 B' w' a1 a2 P' hP'
  refine ⟨fun h hh hh' => ?_, fun j => t1 _ _ _ (fun n i hi => H.large_pos true n i hi j) (a4 j)⟩
  obtain ⟨S', b1, b2, b3, b4⟩ := a3 h hh hh'
  obtain ⟨S, -, c1, c2, c3, c4⟩ := t2 S'
  exact ⟨S, c1 _ _ _ _ (fun n i hi => funext fun j => H.large_pos true n i hi j) b1, fun hi => c2 c (b2 hi),
    fun hi => c3 c' (b3 hi), fun j => c4 j _ (b4 j)⟩

end Plane

#print axioms theorem_6_reversed_isotropic
#print axioms theorem_6_reversed_easyAxis
#print axioms theorem_6_reversed_easyPlane
#print axioms theorem_6_reversed_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
