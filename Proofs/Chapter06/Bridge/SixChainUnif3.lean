import Bridge.SixChainField
import Bridge.SixChainUnif2

/-!
Theorems 6.1 and 6.2 (thm:strong, 13b_precision.tex, l. 5-14; thm:fixed, 13c_distinct.tex, l. 2-7) for the actual finite chains,
from the chain, b and ν alone, with exponents c > 0 that serve for all joint eigenbases and all choices of their roots.

In the text the exponents depend on the interval, on the type and on the parameters.  In `Bridge.SixChainField` they are chosen
after the joint eigenbases at all lengths and the roots of their Baxter polynomials, here before them.  The order is: J, h, Δ,
the boundary terms, b, ν, z; the exponents c; the joint eigenbases and the roots; the law, that is, the Gibbs law conditioned on
N = M_L for any sequence M_L/L → ν or the full Gibbs law; the sequence h_L; the strings.  Apart from this order the statements are
those of `theorem_6_field_*`, word for word.

* `theorem_6_uniform_isotropic`: Δ = ±1;
* `theorem_6_uniform_easyAxis`: ±Δ, Δ > 1;
* `theorem_6_uniform_easyPlane`: ±cos πα, 0 < α ≤ 1/2, rational or not, in the transformed convention;
* `theorem_6_uniform_large`: Δ = cos πα, 1/2 < α < 1, rational or not, in the parameters and the rapidities of the chain itself.

Corollary 1.2 with c_ε chosen before the joint eigenbases is in `Bridge.SixChainUnif`.  For 1/2 < ν < 1 the theorems are applied
to the chain with reversed spins at the field -z (01_statement.tex, l. 126-129, "after spin reversal where required"), whose
joint eigenbases, roots and laws are those of `laws_reversed` in `Bridge.SixChainUnif`.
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

/-- **Theorems 6.1 and 6.2 for the finite chains with Δ = ±1, with exponents chosen before the joint eigenbases and the roots**
(13b_precision.tex, l. 5-14; 13c_distinct.tex, l. 2-7). -/
theorem theorem_6_uniform_isotropic {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg 1) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T : ℕ → ℝ → ℝ, (Class44 z l ∧ Eq42 sLin 1 b l) ∧ BddRows T ∧ Eq43 sLin l T) ∧
    ∀ l T : ℕ → ℝ → ℝ, Class44 z l ∧ Eq42 sLin 1 b l → BddRows T ∧ Eq43 sLin l T → p z = pressureP sLin aLin 1 b l ∧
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
  obtain ⟨p, hp, h1⟩ := theorem_6_field_isotropic hJ h' neg e b
  obtain rfl : p = pressure b 1 := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg 1 e b z)
  refine ⟨_, hp, fun ν hν0 hν1 => ⟨(h1 ν hν0 hν1).1, fun z hz => ⟨((h1 ν hν0 hν1).2 z hz).1, fun l₀ T₀ hl₀ hT₀ =>
    ⟨(((h1 ν hν0 hν1).2 z hz).2 l₀ T₀ hl₀ hT₀).1, fun ρ hρ => ?_⟩⟩⟩⟩
  have h2 := (((h1 ν hν0 hν1).2 z hz).2 l₀ T₀ hl₀ hT₀).2
  have hc := fun B : ∀ n, JointBasis J h' (Main.turn neg 1) e n => number_limit hJ B hz
  obtain ⟨l, T, hl, hT, rfl, rfl⟩ := Main.family_line hl₀ hT₀
  rw [show pressure b 1 = _ from funext (pressP_isotropic hl b)] at hz
  have hD := dens_isotropic (hl z b) (hT z b) hρ
  obtain rfl : (fun j x => T z b j x - holes (l z b) (T z b) j x) = ρ := by
    funext j x
    have h3 : T z b j x - ρ j x = holes (l z b) (T z b) j x := sub_fill _ _ _ (hρ j x)
    rw [← h3]; ring
  have hG : ∀ C : Chains (ruleZ model_rational) ν, C.e.r = e.r → halfR ((e.conv J neg 0).toEnds 0) = halfR C.e := fun C hC =>
    halfR_congr ((conv_ends_r J neg 0 0 e).trans hC.symm)
  have run := run_line_unif (K := ruleZ model_rational) hJ hν0.le hν1 hc (Av := AvR)
    (chart_rational (e.conv J neg 0) (fun j : ℕ => j) (axisH 1) fun j x => T z b j x - holes (l z b) (T z b) j x) hD
  obtain ⟨c, h3, h4⟩ := run
    (fun C hC => by rw [← hC]; exact roots_isotropicC hl hT hν0 hν1 hz C)
    (fun C hC h hh hh' x₁ x₂ h12 hx I hI δ hδ => by
      rw [← hC]; exact piece_isotropicC hl hT hν0 hν1 hz C hh hh' h12 (fun x hx1 => (hx hx1).2) I hI hδ)
    (fun i hi x₁ x₂ h12 hx C hC => by
      rw [hG C hC] at hx
      rw [← hC, hG C hC]; exact far_isotropicC hl hT hν0 hν1 hz C hi h12 hx)
  refine ⟨c, h3, fun B w hw P hP => ⟨fun h hh hh' => ?_, ?_⟩⟩
  · obtain ⟨S, h5, h6, h7⟩ := h4 B w (fun n => ruleZ_admits model_rational (B n) (hw n)) P hP h hh hh'
    refine ⟨S, h5.mono fun n i j x hx => ?_, h6, h7⟩
    rw [posAxis_eq]
    exact hx.2
  · obtain ⟨_, -, h5⟩ := h2 B w hw _ hρ
    exact (h5 P hP).2

/-- **Theorems 6.1 and 6.2 for the finite chains with the anisotropies ±Δ, Δ > 1, with exponents chosen before the joint
eigenbases and the roots** (13b_precision.tex, l. 5-14; 13c_distinct.tex, l. 2-7). -/
theorem theorem_6_uniform_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg Δ) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T : ℕ → AddCircle (2 * π) → ℝ, (Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l) ∧
      BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T) ∧
    ∀ l T : ℕ → AddCircle (2 * π) → ℝ, Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l →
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
  obtain ⟨p, hp, h1⟩ := theorem_6_field_easyAxis hΔ hJ h' neg e b
  obtain rfl : p = pressure b Δ := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg Δ e b z)
  refine ⟨_, hp, fun ν hν0 hν1 => ⟨(h1 ν hν0 hν1).1, fun z hz => ⟨((h1 ν hν0 hν1).2 z hz).1, fun l₀ T₀ hl₀ hT₀ =>
    ⟨(((h1 ν hν0 hν1).2 z hz).2 l₀ T₀ hl₀ hT₀).1, fun ρ hρ => ?_⟩⟩⟩⟩
  have h2 := (((h1 ν hν0 hν1).2 z hz).2 l₀ T₀ hl₀ hT₀).2
  have hc := fun B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n => number_limit hJ B hz
  obtain ⟨l, T, hl, hT, rfl, rfl⟩ := Main.family_circle hΔ rfl hl₀ hT₀
  rw [show pressure b Δ = _ from funext (pressP_easyAxis hΔ hl b)] at hz
  have hD := (dens_easyAxis hΔ (hl z b) (hT z b) hρ).1
  obtain rfl : (fun j x => T z b j x - holes (l z b) (T z b) j x) = ρ := by
    funext j x
    have h3 : T z b j x - ρ j x = holes (l z b) (T z b) j x := sub_fill _ _ _ (hρ j x)
    rw [← h3]; ring
  have hG : ∀ C : Chains (ruleZ (model_trigonometric hΔ)) ν, C.e.r = e.r → halfC ((e.conv J neg 0).toEnds 0) = halfC C.e :=
    fun C hC => halfC_congr ((conv_ends_r J neg 0 0 e).trans hC.symm)
  have run := run_circle_unif (K := ruleZ (model_trigonometric hΔ)) hJ hν0.le hν1 hc (Av := AvC Δ)
    (chart_trigonometric Δ (e.conv J neg 0) (fun j : ℕ => j) (axisH (Real.arcosh Δ))
      fun j x => T z b j x - holes (l z b) (T z b) j x) hD
  obtain ⟨c, h3, h4⟩ := run
    (fun C hC => by rw [← hC]; exact roots_easyAxisC hΔ hl hT hν0 hν1 hz C)
    (fun C hC h hh hh' x₁ x₂ h12 hx _ I hI δ hδ => by
      rw [← hC]; exact piece_easyAxisC hΔ hl hT hν0 hν1 hz C hh hh' h12 hx I hI hδ)
    (fun i hi x₁ x₂ h12 hx hx' C hC => by
      rw [hG C hC] at hx'
      rw [← hC, hG C hC]; exact far_easyAxisC hΔ hl hT hν0 hν1 hz C hi h12 hx hx')
  refine ⟨c, h3, fun B w hw P hP => ⟨fun h hh hh' => ?_, ?_⟩⟩
  · obtain ⟨S, h5, h6, h7⟩ := h4 B w (fun n => ruleZ_admits (model_trigonometric hΔ) (B n) (hw n)) P hP h hh hh'
    refine ⟨S, h5.mono fun n i j x hx => ?_, h6, h7⟩
    rw [posAxis_eq]
    exact hx.2
  · obtain ⟨_, -, h5⟩ := h2 B w hw _ hρ
    exact (h5 P hP).2

end Axis

/-! ### |Δ| < 1 -/

section Plane
open Asg Trunc Plane LinesAxis

/-- **Theorems 6.1 and 6.2 for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not, with exponents
chosen before the joint eigenbases and the roots** (13b_precision.tex, l. 5-14; 13c_distinct.tex, l. 2-7). -/
theorem theorem_6_uniform_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (neg : Bool) (e : Boundary)
    (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ))
      atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T H, Equil α b z l T H) ∧ ∀ l T H : ℕ → ℝ → ℝ, Equil α b z l T H → p z = pressP α b z l ∧
    -- the exponents, before the joint eigenbases and the roots
    ∃ (c : {j // Main.Listed α j} → ℝ → ℝ → ℝ) (c' : ℝ → ℝ → ℝ), (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ (∀ a₁ a₂, 0 < c' a₁ a₂) ∧
    ∀ (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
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
  obtain ⟨p, hp, h1⟩ := theorem_6_field_easyPlane h0 h hJ h' neg e b
  obtain rfl : p = pressure b (Real.cos (π * α)) := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e b z)
  refine ⟨_, hp, fun ν hν0 hν1 => ⟨(h1 ν hν0 hν1).1, fun z hz => ⟨((h1 ν hν0 hν1).2 z hz).1, fun l₀ T₀ H₀ hS₀ =>
    ⟨(((h1 ν hν0 hν1).2 z hz).2 l₀ T₀ H₀ hS₀).1, ?_⟩⟩⟩⟩
  have h2 := (((h1 ν hν0 hν1).2 z hz).2 l₀ T₀ H₀ hS₀).2
  have hc := fun B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n => number_limit hJ B hz
  obtain ⟨l, T, H, hS, rfl, rfl, rfl⟩ := FieldZ.family h0 h hS₀
  by_cases hi : Irrational α
  · -- Theorem 6.2
    have hL := inf_of_irrational h0 h hi
    have hG : ∀ C : Chains (rulePlane (anyRule (π*α))) ν, C.e.r = e.r → halfR ((e.conv J neg 0).toEnds 0) = halfR C.e :=
      fun C hC => halfR_congr ((conv_ends_r J neg 0 0 e).trans hC.symm)
    have run := run_line_unif (K := rulePlane (anyRule (π*α))) hJ hν0.le hν1 hc (Av := AvP (kinds h0 h (len_top h0 h hi)))
      (chart_hyperbolic α (e.conv J neg 0) (fun i : Sp ⊤ => i.1.len α) (fun i k => angle α i.1 k) (rhoS ⊤ α b z))
      (Dn_of_competitor hL (eqComp hL b z))
    obtain ⟨c, h3, h4⟩ := run
      (fun C hC => by rw [← hC]; exact roots_irrationalC h0 h hi hν0 hν1 hz C)
      (fun C hC x hh hh' x₁ x₂ h12 hx I _ δ hδ => by
        rw [← hC]; exact piece_irrationalC h0 h hi hν0 hν1 hz C hh hh' h12 (fun x hx1 => (hx hx1).2) I hδ)
      (fun i _ x₁ x₂ h12 hx C hC => by
        rw [hG C hC] at hx
        rw [← hC, hG C hC]; exact far_irrationalC h0 h hi hν0 hν1 hz C i h12 hx)
    refine ⟨fun j => c (kinds h0 h (len_top h0 h hi) j), fun _ _ => 1, fun _ _ _ => h3 _ _ _, fun _ _ => one_pos,
      fun B w hw hw' P hP => ⟨fun x hx hx' => ?_, let ⟨_, _, _, _, h5⟩ := h2 B w hw hw'; (h5 P hP).2⟩⟩
    obtain ⟨S, h5, h6, h7⟩ := h4 B w (fun n => rulePlane_admits _ (B n) (any_admits (B n) (hw n))) P hP x hx hx'
    obtain ⟨h8, h9⟩ := strong_kinds h0 h (len_top h0 h hi) (hS b z) h5 h7
    exact ⟨_, h8, fun _ => h6.rename _ _ (kinds_angle h0 h _), fun h10 => absurd hi h10, h9⟩
  · -- Theorem 6.1, second sentence
    obtain ⟨q, s, -, hqs, hα⟩ := FieldZ.lowest_terms h0 hi
    obtain ⟨K, m, hK, hs, hm, hsK, rfl, rfl⟩ := Rational.model_of hqs hα h0 h
    have hn : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0 := Lines.sinh_ne h0 (by linarith)
    have hG : ∀ C : Chains (rulePlane (presetRule m.p m.hs hn Rel.rellich_sector)) ν, C.e.r = e.r →
        halfR ((e.conv J neg 0).toEnds 0) = halfR C.e := fun C hC => halfR_congr ((conv_ends_r J neg 0 0 e).trans hC.symm)
    have run := run_exp_unif (K := rulePlane (presetRule m.p m.hs hn Rel.rellich_sector)) hJ hν0.le hν1 hc
      (Av := AvP (kinds h0 h hK.isLen.eq_len))
      (chart_hyperbolic α (e.conv J neg 0) (fun i : Sp (K:ℕ∞) => i.1.len α) (fun i k => angle α i.1 k) (rhoS K α b z))
      (Dn_of_competitor hK.isLen (eqComp hK.isLen b z))
    obtain ⟨c, h3, h4⟩ := run
      (fun C hC => by rw [← hC]; exact roots_rationalC hK hs hm hsK hν0 hν1 hz C)
      (fun x₁ x₂ h12 hx C hC => by
        rw [hG C hC] at hx
        rw [← hC]; exact piece_rationalC hK hs hm hsK hν0 hν1 hz C h12 hx)
    refine ⟨fun _ => c, c, fun _ => h3, h3, fun B w hw hw' P hP =>
      ⟨fun x hx hx' => ?_, let ⟨_, _, _, _, h5⟩ := h2 B w hw hw'; (h5 P hP).2⟩⟩
    obtain ⟨S, h5, h6, h7⟩ := h4 B w (fun n => rulePlane_admits _ (B n) (hw' _ _ hqs hα n)) P hP x hx hx'
    obtain ⟨h8, h9⟩ := strong_kinds h0 h hK.isLen.eq_len (hS b z) h5 h7
    exact ⟨_, h8, fun h10 => absurd h10 hi, fun _ => h6.rename _ _ (kinds_angle h0 h _), h9⟩

/-- **Theorems 6.1 and 6.2 for the finite chains with Δ = cos πα, 1/2 < α < 1, rational or not, with exponents chosen before the
joint eigenbases and the roots** (13b_precision.tex, l. 5-14; 13c_distinct.tex, l. 2-7), in the parameters and the rapidities of
the chain itself. -/
theorem theorem_6_uniform_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (e : Boundary) (b : ℝ) :
    ∃ p : ℝ → ℝ,
    (∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (p z))) ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → (∃! z, z ≤ 0 ∧ HasDerivAt p (ν - 1/2) z) ∧ ∀ z, HasDerivAt p (ν - 1/2) z →
    (∃ l T H, Equil (1-α) (-b) z l T H) ∧ ∀ l T H : ℕ → ℝ → ℝ, Equil (1-α) (-b) z l T H → p z = pressP (1-α) (-b) z l ∧
    -- the exponents, before the joint eigenbases and the roots
    ∃ (c : {j // Main.Listed (1-α) j} → ℝ → ℝ → ℝ) (c' : ℝ → ℝ → ℝ), (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ (∀ a₁ a₂, 0 < c' a₁ a₂) ∧
    ∀ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
    (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) → ∀ P ∈ Laws B b z ν,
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
  obtain ⟨p, hp, h5⟩ := theorem_6_field_large h1 h2 hJ h' e b
  -- the transformed chain has the angle 1-α and the temperature -b
  obtain ⟨p', hp', h6⟩ := theorem_6_uniform_easyPlane h3 h4 hJ h' true e (-b)
  obtain rfl : p' = p := funext fun z => tendsto_nhds_unique (hp' z) (by
    rw [← large_angle α, show Main.turn true (-b) = b from neg_neg b]; exact hp z)
  refine ⟨_, hp, fun ν hν0 hν1 => ⟨(h5 ν hν0 hν1).1, fun z hz => ⟨((h5 ν hν0 hν1).2 z hz).1, fun l T H hS =>
    ⟨(((h5 ν hν0 hν1).2 z hz).2 l T H hS).1, ?_⟩⟩⟩⟩
  obtain ⟨c, c', h7, h8, h9⟩ := (((h6 ν hν0 hν1).2 z hz).2 l T H hS).2
  refine ⟨fun j => flipC (e.conv J true 0) (c j), flipC (e.conv J true 0) c', fun j => flipC_pos _ (h7 j), flipC_pos _ h8,
    fun B w hw hw' P hP => ⟨fun h hh hh' => ?_, let ⟨_, _, _, _, a⟩ := (((h5 ν hν0 hν1).2 z hz).2 l T H hS).2 B w hw hw';
      (a P hP).2⟩⟩
  have hw₁ : ∀ n, Roots (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k) :=
    fun n i => (line_mirror (B n) i).1 (hw n i)
  obtain ⟨S, s1, s2, s3, s4⟩ := (h9 (fun n => recast (B n) (large_angle α)) (fun n i k => mirror (w n i k)) hw₁ hw' P
    (laws_recast B hP)).1 h hh hh'
  obtain ⟨S', t1, t2, t3, t4⟩ := large_law h1 h2 hS hw₁ s1
  exact ⟨S', t1, fun a => t2 c (s2 (by simpa using a.natCast_sub 1)),
    fun a => t3 c' (s3 fun a' : Irrational (1-α) => a (by simpa using a'.natCast_sub 1)), fun j => t4 j (s4 j)⟩

end Plane

#print axioms theorem_6_uniform_isotropic
#print axioms theorem_6_uniform_easyAxis
#print axioms theorem_6_uniform_easyPlane
#print axioms theorem_6_uniform_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
