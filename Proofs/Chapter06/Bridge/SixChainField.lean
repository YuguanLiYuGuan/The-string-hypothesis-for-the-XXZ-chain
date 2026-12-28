import Bridge.SixChainAxis
import Bridge.SixChainIso
import Bridge.SixChainLarge
import Bridge.FieldZ

/-!
Theorems 6.1 and 6.2 (thm:strong, 13b_precision.tex, l. 5-15; thm:fixed, 13c_distinct.tex, l. 2-7) for the actual finite chains,
from the chain, b and ν alone.

In `Bridge.SixChainIso`, `Bridge.SixChainAxis`, `Bridge.SixChainPlane`, `Bridge.SixChainRat` and `Bridge.SixChainLarge` the field
z is the point where the function P of the integral equations has the derivative ν - 1/2, and l, T, H are solutions for all b, z.
Here the pressure is that of the chain, as in `Bridge.FieldZ`: the limits p(b,z) = lim L⁻¹ log Z_L exist for all real z, and
for every 0 < ν ≤ 1/2 there is exactly one z ≤ 0 with p_z(b,z) = ν - 1/2.  At this z the integral equations have a solution, and
for every solution l, T, H at (b,z) the conclusions of the theorems in these files hold, word for word.

* `theorem_6_field_isotropic`: Δ = ±1;
* `theorem_6_field_easyAxis`: ±Δ, Δ > 1;
* `theorem_6_field_easyPlane`: ±cos πα, 0 < α ≤ 1/2, rational or not, in the transformed convention;
* `theorem_6_field_large`: Δ = cos πα, 1/2 < α < 1, rational or not, in the parameters and the rapidities of the chain itself.

In the easy plane the strings S have the property `FixedWith` (Theorem 6.2) if α is irrational, and the property `ExpWith`
(Theorem 6.1, second sentence) if α is rational.  The exponents are chosen after ν, the bases and the roots, and before the law,
the sequence h and the strings.  The hypotheses on the bases and the roots are those of `Bridge.FieldZ`.  Such bases and roots
exist for every chain: `LinesAxis.exists_roots_isotropic`, `LinesAxis.exists_roots_easyAxis`, `FieldZ.exists_basis`,
`FieldZ.exists_basis_large`.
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
open Lim Axis Inv Seg LinesAxis

/-- **Theorems 6.1 and 6.2 for the finite chains with Δ = ±1 from the chain, b and ν alone** (13b_precision.tex, l. 5-15;
13c_distinct.tex, l. 2-7).  p, z, l and T are those of `FieldZ.theorem_A_isotropic`, and the conclusion is that of
`theorem_6_isotropic`. -/
theorem theorem_6_field_isotropic {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg 1) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T : ℕ → ℝ → ℝ, (Class44 z l ∧ Eq42 sLin 1 b l) ∧ BddRows T ∧ Eq43 sLin l T) ∧
    ∀ l T : ℕ → ℝ → ℝ, Class44 z l ∧ Eq42 sLin 1 b l → BddRows T ∧ Eq43 sLin l T → p z = pressureP sLin aLin 1 b l ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
    (∀ n, RootsZ 0 rational (B n) (w n)) →
    ∀ ρ : ℕ → ℝ → ℝ, (∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) →
    -- the conclusion of `theorem_6_isotropic`
    ∃ c : ℕ → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (Main.turn neg b) z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : ℕ => j) (e.r * (B n).minority i),
          StrongStrings rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ
            (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i))) h S ∧
          FixedWith rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) c S ∧
          ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
      ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0)
        (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i)) j) (T j) := by
  obtain ⟨p, hp, h1⟩ := FieldZ.theorem_A_isotropic hJ h' neg e b
  obtain rfl : p = pressure b 1 := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg 1 e b z)
  refine ⟨_, hp, fun ν hν0 hν1 => ⟨(h1 ν hν0 hν1).1, fun z hz => ⟨((h1 ν hν0 hν1).2 z hz).1, fun l₀ T₀ hl₀ hT₀ =>
    ⟨(((h1 ν hν0 hν1).2 z hz).2 l₀ T₀ hl₀ hT₀).1, fun B w hw ρ hρ => ?_⟩⟩⟩⟩
  obtain ⟨l, T, hl, hT, rfl, rfl⟩ := Main.family_line hl₀ hT₀
  rw [show pressure b 1 = _ from funext (pressP_isotropic hl b)] at hz
  exact theorem_6_isotropic hl hT hJ B hw hν0 hν1 hz hρ

/-- **Theorems 6.1 and 6.2 for the finite chains with the anisotropies ±Δ, Δ > 1, from the chain, b and ν alone**
(13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7).  p, z, l and T are those of `FieldZ.theorem_A_easyAxis`, and the
conclusion is that of `theorem_6_easyAxis`. -/
theorem theorem_6_field_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg Δ) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T : ℕ → AddCircle (2 * π) → ℝ, (Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l) ∧
      BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T) ∧
    ∀ l T : ℕ → AddCircle (2 * π) → ℝ, Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l →
    BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T →
    p z = pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) →
    ∀ ρ : ℕ → AddCircle (2 * π) → ℝ, (∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) →
    -- the conclusion of `theorem_6_easyAxis`
    ∃ c : ℕ → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (Main.turn neg b) z ν,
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
  obtain ⟨p, hp, h1⟩ := FieldZ.theorem_A_easyAxis hΔ hJ h' neg e b
  obtain rfl : p = pressure b Δ := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg Δ e b z)
  refine ⟨_, hp, fun ν hν0 hν1 => ⟨(h1 ν hν0 hν1).1, fun z hz => ⟨((h1 ν hν0 hν1).2 z hz).1, fun l₀ T₀ hl₀ hT₀ =>
    ⟨(((h1 ν hν0 hν1).2 z hz).2 l₀ T₀ hl₀ hT₀).1, fun B w hw ρ hρ => ?_⟩⟩⟩⟩
  obtain ⟨l, T, hl, hT, rfl, rfl⟩ := Main.family_circle hΔ rfl hl₀ hT₀
  rw [show pressure b Δ = _ from funext (pressP_easyAxis hΔ hl b)] at hz
  exact theorem_6_easyAxis hΔ hl hT hJ B hw hν0 hν1 hz hρ

end Axis

/-! ### |Δ| < 1 -/

/-- **Theorems 6.1 and 6.2 for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not, from the chain, b
and ν alone** (13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7).  p, z, l, T, H, the bases and the roots are those of
`FieldZ.theorem_A`; at α = q/s in lowest terms the roots are those of the prescription 02_spectrum.tex, l. 197-211.  The
conclusion is that of `theorem_6_irrational` if α is irrational and that of `theorem_6_rational` if α is rational. -/
theorem theorem_6_field_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary)
    (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ))
      atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T H, Equil α b z l T H) ∧ ∀ l T H : ℕ → ℝ → ℝ, Equil α b z l T H → p z = pressP α b z l ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
    -- the conclusions of `theorem_6_irrational` and `theorem_6_rational`
    ∃ (c : {j // Main.Listed α j} → ℝ → ℝ → ℝ) (c' : ℝ → ℝ → ℝ), (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ (∀ a₁ a₂, 0 < c' a₁ a₂) ∧
      ∀ P ∈ Laws B (Main.turn neg b) z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed α j} => (entry α j).u) (e.r * (B n).minority i),
          StrongStrings (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) (fun j => rhoP α z l T j)
            (fun n i j => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
              (e.r * (B n).minority i) j) h S ∧
          (Irrational α → FixedWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) c S) ∧
          (¬ Irrational α → ExpWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
            (fun j k => theta α j k) c' S) ∧
          ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (rhoP α z l T j)) ∧
      ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
        (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
        (totP α T j) := by
  obtain ⟨p, hp, h1⟩ := FieldZ.theorem_A h0 h hJ h' neg e b
  obtain rfl : p = pressure b (Real.cos (π * α)) := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e b z)
  refine ⟨_, hp, fun ν hν0 hν1 => ⟨(h1 ν hν0 hν1).1, fun z hz => ⟨((h1 ν hν0 hν1).2 z hz).1, fun l₀ T₀ H₀ hS₀ =>
    ⟨(((h1 ν hν0 hν1).2 z hz).2 l₀ T₀ H₀ hS₀).1, fun B w hw hw' => ?_⟩⟩⟩⟩
  obtain ⟨l, T, H, hS, rfl, rfl, rfl⟩ := FieldZ.family h0 h hS₀
  rw [FieldZ.pressure_eq h0 h hS b] at hz
  by_cases hi : Irrational α
  · obtain ⟨c, h2, h3⟩ := theorem_6_irrational h0 h hi hS hJ B hw hν0 hν1 hz
    exact ⟨c, fun _ _ => 1, h2, fun _ _ => one_pos, fun P hP => ⟨fun x hx hx' =>
      let ⟨S, h4, h5, h6⟩ := (h3 P hP).1 x hx hx'; ⟨S, h4, fun _ => h5, fun h7 => absurd hi h7, h6⟩, (h3 P hP).2⟩⟩
  · obtain ⟨q, s, -, hc, hα⟩ := FieldZ.lowest_terms h0 hi
    obtain ⟨c, h2, h3⟩ := theorem_6_rational hc hα h0 h hS hJ B (hw' q s hc hα) hν0 hν1 hz
    exact ⟨fun _ => c, c, fun _ => h2, h2, fun P hP => ⟨fun x hx hx' =>
      let ⟨S, h4, h5, h6⟩ := (h3 P hP).1 x hx hx'; ⟨S, h4, fun h7 => absurd h7 hi, fun _ => h5, h6⟩, (h3 P hP).2⟩⟩

/-- **Theorems 6.1 and 6.2 for the finite chains with Δ = cos πα, 1/2 < α < 1, rational or not, from the chain, b and ν alone**
(13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7), in the parameters b, z and the rapidities of the chain itself.  p, z,
l, T, H, the bases and the roots are those of `FieldZ.theorem_A_large`; if 1-α = q/s in lowest terms, the roots iπ - w of the
transformed chain are those of the prescription 02_spectrum.tex, l. 197-211, at the angle 1-α.  The conclusion is that of
`theorem_6_irrational_large` if α is irrational and that of `theorem_6_rational_large` if α is rational. -/
theorem theorem_6_field_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T H, Equil (1-α) (-b) z l T H) ∧ ∀ l T H : ℕ → ℝ → ℝ, Equil (1-α) (-b) z l T H → p z = pressP (1-α) (-b) z l ∧
    ∀ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
    (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) →
    -- the conclusions of `theorem_6_irrational_large` and `theorem_6_rational_large`
    ∃ (c : {j // Main.Listed (1-α) j} → ℝ → ℝ → ℝ) (c' : ℝ → ℝ → ℝ), (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ (∀ a₁ a₂, 0 < c' a₁ a₂) ∧
      ∀ P ∈ Laws B b z ν,
      (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed (1-α) j} => lenR α j) (e.r * (B n).minority i),
          StrongStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) (fun j => rhoP (1-α) z l T j)
            (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
              (e.r * (B n).minority i) j) h S ∧
          (Irrational α → FixedWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) c S) ∧
          (¬ Irrational α → ExpWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
            (fun j k => thetaR α j k) c' S) ∧
          ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z l T j)) ∧
      ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
        (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
        (totP (1-α) T j) := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  obtain ⟨p, hp, h5⟩ := FieldZ.theorem_A_large h1 h2 hJ h' e b
  obtain rfl : p = pressure (-b) (Real.cos (π * (1-α))) := funext fun z => tendsto_nhds_unique (hp z) (by
    have h6 := partZ_limit (h := h') hJ true (Real.cos (π * (1-α))) e (-b) z
    rwa [← large_angle α, show Main.turn true (-b) = b from neg_neg b] at h6)
  refine ⟨_, hp, fun ν hν0 hν1 => ⟨(h5 ν hν0 hν1).1, fun z hz => ⟨((h5 ν hν0 hν1).2 z hz).1, fun l₀ T₀ H₀ hS₀ =>
    ⟨(((h5 ν hν0 hν1).2 z hz).2 l₀ T₀ H₀ hS₀).1, fun B w hw hw' => ?_⟩⟩⟩⟩
  obtain ⟨l, T, H, hS, rfl, rfl, rfl⟩ := FieldZ.family h3 h4 hS₀
  rw [FieldZ.pressure_eq h3 h4 hS (-b)] at hz
  by_cases hi : Irrational α
  · obtain ⟨c, h6, h7⟩ := theorem_6_irrational_large h1 h2 hi hS hJ B hw hν0 hν1 hz
    exact ⟨c, fun _ _ => 1, h6, fun _ _ => one_pos, fun P hP => ⟨fun x hx hx' =>
      let ⟨S, a1, a2, a3⟩ := (h7 P hP).1 x hx hx'; ⟨S, a1, fun _ => a2, fun a4 => absurd hi a4, a3⟩, (h7 P hP).2⟩⟩
  · obtain ⟨q, s, -, hc, hα⟩ := FieldZ.lowest_terms h3 fun a : Irrational (1-α) => hi (by simpa using a.natCast_sub 1)
    obtain ⟨c, h6, h7⟩ := theorem_6_rational_large hc hα h1 h2 hS hJ B (hw' q s hc hα) hν0 hν1 hz
    exact ⟨fun _ => c, c, fun _ => h6, h6, fun P hP => ⟨fun x hx hx' =>
      let ⟨S, a1, a2, a3⟩ := (h7 P hP).1 x hx hx'; ⟨S, a1, fun a4 => absurd a4 hi, fun _ => a2, a3⟩, (h7 P hP).2⟩⟩

#print axioms theorem_6_field_isotropic
#print axioms theorem_6_field_easyAxis
#print axioms theorem_6_field_easyPlane
#print axioms theorem_6_field_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
