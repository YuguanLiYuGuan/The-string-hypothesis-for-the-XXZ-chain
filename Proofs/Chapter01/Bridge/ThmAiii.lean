import Bridge.Uncond
import AnnalsGibbs.ClaudeTBAMainI5

/-!
Theorem A(iii) for the finite chains, without a premise.

The statement files `ClaudeTBAMainI4`, `ClaudeTBAMainI5` contain Theorem A(iii) with one premise on the finite chain, `hP`:
L⁻¹ log Z_L(b,z) → P(b,z) for all real b and z.  `Bridge.Uncond` proves it for Δ = 1, Δ > 1 and Δ = cos πα, 0 < α ≤ 1/2.  Here it
is transferred to the partition function `Main.partZ` of the statement files, that is to every boundary condition
(`Main.Boundary`), to both signs of the anisotropy (01_statement.tex:32-38) and to 1/2 < α < 1, and the conclusions of Theorem
A(iii) are drawn.  The constant J in (1.1) is not zero; this is a hypothesis of the paper (01_statement.tex:14).

* `press_turn`, `hP_of`: the pressure at (±Δ, ±b) and the limit for `Main.partZ`;
* `hP_isotropic`, `hP_easyAxis`, `hP_easyPlane`, `hP_large`: the premise `hP` of the theorems `Main.theorem_A_*`,
  `Main.theorem_A_iii_*`, `Main.corollary_1_2_*`;
* `theorem_A_iii_isotropic`, `_easyAxis`, `_easyPlane`, `_easyPlane_large`: Theorem A(iii).  For every real b and 0 < ν ≤ 1/2
  there is exactly one z ≤ 0 with p_z(b,z) = ν - 1/2, and at this z: the equilibrium solution is unique; (1.7) holds, where S_YY,
  e and ν are the sums of convergent series with integrable terms (`Main.YYSums`, `Main.YYSumsP`), together with the limits
  `Main.ChainLimits` for the chains; and every competitor satisfies the Yang–Yang inequality S' - be' + z(ν' - 1/2) ≤ p, with
  equality only at equilibrium.  The conclusions are word for word those of the theorems with the same names in the namespace
  `Main`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Main

/-- The pressure is the same function of the transformed parameters: p(-Δ; -b, z) = p(Δ; b, z). -/
theorem press_turn (neg : Bool) (Δ b z : ℝ) : Chain.press (turn neg Δ) (turn neg b) z = Chain.press Δ b z := by
  cases neg
  · rfl
  · exact Chain.press_neg Δ b z

/-- L⁻¹ log Z_L → P for the anisotropy ±Δ and the parameter ±b from p = P at Δ, for every boundary condition. -/
theorem hP_of {J h Δ : ℝ} (hJ : J ≠ 0) (neg : Bool) (e : Boundary) {P : ℝ → ℝ → ℝ}
    (H : ∀ b z, Chain.press Δ b z = P b z) (b z : ℝ) :
    Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg Δ) e (turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (P b z)) := by
  have h1 := Chain.press_tendsto hJ h e.hm e.hp (fun _ => e.ang) e.per (turn neg Δ) (turn neg b) z
  rw [press_turn, H] at h1
  exact h1.congr fun n => by rw [partZ_eq]; rfl

section Limits
variable {J h : ℝ} (hJ : J ≠ 0)
include hJ

/-- **The premise `hP` at Δ = ±1**, of `Main.theorem_A_isotropic`, `Main.theorem_A_iii_isotropic` and
`Main.corollary_1_2_isotropic`. -/
theorem hP_isotropic {l : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
    (neg : Bool) (e : Boundary) (b z : ℝ) :
    Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg 1) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressureP sLin aLin 1 b (l z b))) :=
  hP_of (P := fun b z => pressureP sLin aLin 1 b (l z b)) hJ neg e (fun b z => by
    rw [pressureP_eq]
    exact press_isotropic (pressure_analytic 1 z) (fun b => nonlinear_iff.2 (hl z b)) b) b z

/-- **The premise `hP` for the anisotropies ±Δ, Δ > 1**, of `Main.theorem_A_easyAxis`, `Main.theorem_A_iii_easyAxis` and
`Main.corollary_1_2_easyAxis`. -/
theorem hP_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {l : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir t) (Real.sinh t) b (l z b)) (neg : Bool) (e : Boundary) (b z : ℝ) :
    Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg Δ) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b))) := by
  subst ht
  exact hP_of (P := fun b z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    hJ neg e (fun b z => by
      rw [pressureP_eq, sCir_eq]
      exact press_easyAxis hΔ (pressure_analytic Δ z) (fun b => nonlinear_iff.2 (by rw [← sCir_eq]; exact hl z b)) b) b z

/-- **The premise `hP` for the anisotropies ±cos πα, 0 < α ≤ 1/2**, of `Main.theorem_A_easyPlane`,
`Main.theorem_A_iii_easyPlane` and `Main.corollary_1_2_easyPlane`. -/
theorem hP_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {l T K : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (K b z)) (neg : Bool) (e : Boundary) (b z : ℝ) :
    Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg (Real.cos (π * α))) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP α b z (l b z))) :=
  hP_of (P := fun b z => pressP α b z (l b z)) hJ neg e (fun b z => by
    rw [pressP_eq h0 h1 (hS b z)]
    exact press_easyPlane (fun _ _ _ _ _ => pressure_analytic _ z) h0 h1 b) b z

/-- **The premise `hP` for Δ = cos πα, 1/2 < α < 1**, of `Main.theorem_A_easyPlane_large`, `_original`,
`Main.theorem_A_iii_easyPlane_large` and `Main.corollary_1_2_easyPlane_large`. -/
theorem hP_large {α Δ : ℝ} (h1 : 1/2 < α) (h2 : α < 1) (hΔ : Δ = Real.cos (π * α)) {l T K : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (K b z)) (e : Boundary) (b z : ℝ) :
    Tendsto (fun n : ℕ => Real.log (partZ J h Δ e b z n) / (n+2 : ℕ)) atTop (𝓝 (pressP (1-α) (-b) z (l (-b) z))) := by
  have h3 := hP_easyPlane hJ (h := h) (by linarith : 0 < 1-α) (by linarith : 1-α ≤ 1/2) hS true e (-b) z
  have e1 : turn true (Real.cos (π * (1-α))) = Δ := by
    change -Real.cos (π * (1-α)) = _
    rw [hΔ, show π * (1-α) = π - π * α by ring, Real.cos_pi_sub, neg_neg]
  have e2 : turn true (-b) = b := neg_neg b
  rw [e1, e2] at h3
  exact h3

/-- **Theorem A(iii) for the finite chains with Δ = ±1** (01_statement.tex, l. 122-127 and 144-160), without a premise.  l, T
solve (4.2)-(4.4), and P is the function (4.8), P = p.  For every real b and 0 < ν ≤ 1/2 there is exactly one z ≤ 0 with
p_z(b,z) = ν - 1/2.  At this z, with ρ_j = T_j/(1+e^{l_j}): the equilibrium solution is unique; Σ_j j∫ρ_j = ν;
p = S_YY - be + z(ν - 1/2) with S_YY = Σ_j ∫T_jH₂(ρ_j/T_j) and e = 4πΣ_j ∫a_jρ_j = -p_b; the free energies of the sectors and the
energies per site have the limits `ChainLimits`; and every competitor satisfies S' - be' + z(ν' - 1/2) ≤ p, with equality only at
equilibrium. -/
theorem theorem_A_iii_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) {neg : Bool} {e : Boundary}
    (B : ∀ n, JointBasis J h (turn neg 1) e n) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z →
      ∀ ρ : ℕ → ℝ → ℝ, (∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x))) →
      -- the equilibrium solution is unique
      (∀ l' T', Class44 z l' ∧ Eq42 sLin 1 b l' → BddRows T' ∧ Eq43 sLin l' T' →
        ∀ j, 1 ≤ j → l' j = l z b j ∧ T' j = T z b j) ∧
      -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = 4πΣ_j ∫a_jρ_j, ν = Σ_j j∫ρ_j
      (∃ S en : ℝ, YYSums aLin 1 (T z b) ρ S en ν ∧
        HasDerivAt (fun b => pressureP sLin aLin 1 b (l z b)) (-en) b ∧
        pressureP sLin aLin 1 b (l z b) = S - b * en + z * (ν - 1 / 2) ∧
        ChainLimits B (turn neg b) z ν (pressureP sLin aLin 1 b (l z b)) (turn neg en)) ∧
      -- the Yang–Yang principle
      Competes sLin (hole (l z b) (T z b)) (T z b) ∧
      ∀ H' T', Competes sLin H' T' → ∃ S' e' ν' : ℝ, YYSums aLin 1 T' (fun j x => T' j x - H' j x) S' e' ν' ∧
        S' - b * e' + z * (ν' - 1 / 2) ≤ pressureP sLin aLin 1 b (l z b) ∧
        (S' - b * e' + z * (ν' - 1 / 2) = pressureP sLin aLin 1 b (l z b) ↔
          ∀ j, 1 ≤ j → H' j =ᵐ[volume] hole (l z b) (T z b) j ∧ T' j =ᵐ[volume] T z b j) :=
  Main.theorem_A_iii_isotropic hl hT B (hP_isotropic hJ hl neg e) b h0 h1

/-- **Theorem A(iii) for the finite chains with the anisotropies ±Δ, Δ > 1**, without a premise: the assertions of
`theorem_A_iii_isotropic` on the circle ℝ/2πℤ, with t = arcosh Δ and e = 4π sinh t Σ_j ∫a_jρ_j. -/
theorem theorem_A_iii_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir t) (Real.sinh t) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir t) (l z b) (T z b)) {neg : Bool} {e : Boundary}
    (B : ∀ n, JointBasis J h (turn neg Δ) e n) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (ν - 1 / 2) z →
      ∀ ρ : ℕ → AddCircle (2 * π) → ℝ, (∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x))) →
      -- the equilibrium solution is unique
      (∀ l' T', Class44 z l' ∧ Eq42 (sCir t) (Real.sinh t) b l' → BddRows T' ∧ Eq43 (sCir t) l' T' →
        ∀ j, 1 ≤ j → l' j = l z b j ∧ T' j = T z b j) ∧
      -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = 4π sinh t Σ_j ∫a_jρ_j, ν = Σ_j j∫ρ_j
      (∃ S en : ℝ, YYSums (aCir t) (Real.sinh t) (T z b) ρ S en ν ∧
        HasDerivAt (fun b => pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (-en) b ∧
        pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b) = S - b * en + z * (ν - 1 / 2) ∧
        ChainLimits B (turn neg b) z ν (pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b)) (turn neg en)) ∧
      -- the Yang–Yang principle
      Competes (sCir t) (hole (l z b) (T z b)) (T z b) ∧
      ∀ H' T', Competes (sCir t) H' T' →
        ∃ S' e' ν' : ℝ, YYSums (aCir t) (Real.sinh t) T' (fun j x => T' j x - H' j x) S' e' ν' ∧
        S' - b * e' + z * (ν' - 1 / 2) ≤ pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b) ∧
        (S' - b * e' + z * (ν' - 1 / 2) = pressureP (sCir t) (aCir t) (Real.sinh t) b (l z b) ↔
          ∀ j, 1 ≤ j → H' j =ᵐ[volume] hole (l z b) (T z b) j ∧ T' j =ᵐ[volume] T z b j) :=
  Main.theorem_A_iii_easyAxis hΔ ht hl hT B (hP_easyAxis hJ hΔ ht hl neg e) b h0 h1

/-- **Theorem A(iii) for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2**, rational or not, without a premise.
l, T, H solve (4.22), and P is the function (4.27), P = p.  For every real b and 0 < ν ≤ 1/2 there is exactly one z ≤ 0 with
p_z(b,z) = ν - 1/2.  At this z, with the densities ρ_j = T_jϑ_j of the types of Definition 1.1: the equilibrium solution is
unique; Σ_j u_j∫ρ_j = ν; p = S_YY - be + z(ν - 1/2) with S_YY = Σ_j ∫T_jH₂(ρ_j/T_j) and
e = 4π sin(πα) Σ_j σ_j∫K_{A_j}ρ_j = -p_b; the limits `ChainLimits` hold; and every competitor satisfies
S' - be' + z(ν' - 1/2) ≤ p, with equality only at equilibrium. -/
theorem theorem_A_iii_easyPlane {α : ℝ} (h2 : 0 < α) (h3 : α ≤ 1/2) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z)) {neg : Bool} {e : Boundary}
    (B : ∀ n, JointBasis J h (turn neg (Real.cos (π * α))) e n) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z →
      ∀ ρ : ℕ → ℝ → ℝ, ρ = rhoP α z (l b z) (T b z) →
      -- the equilibrium solution is unique
      (∀ l' T' H', Equil α b z l' T' H' → ∀ j, 1 ≤ j → Reached α j → l' j = l b z j ∧ T' j = T b z j ∧ H' j = H b z j) ∧
      -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = 4π sin(πα) Σ_j σ_j∫K_{A_j}ρ_j, ν = Σ_j u_j∫ρ_j
      (∃ S en : ℝ, YYSumsP α (T b z) ρ S en ν ∧
        HasDerivAt (fun b => pressP α b z (l b z)) (-en) b ∧
        pressP α b z (l b z) = S - b * en + z * (ν - 1 / 2) ∧
        ChainLimits B (turn neg b) z ν (pressP α b z (l b z)) (turn neg en)) ∧
      -- the Yang–Yang principle
      CompetesP α (T b z) ρ ∧
      ∀ T' ρ', CompetesP α T' ρ' → ∃ S' e' ν' : ℝ, YYSumsP α T' ρ' S' e' ν' ∧
        S' - b * e' + z * (ν' - 1 / 2) ≤ pressP α b z (l b z) ∧
        (S' - b * e' + z * (ν' - 1 / 2) = pressP α b z (l b z) ↔
          ∀ j, Listed α j → totP α T' j =ᵐ[volume] totP α (T b z) j ∧ ρ' j =ᵐ[volume] ρ j) :=
  Main.theorem_A_iii_easyPlane h2 h3 hS B (hP_easyPlane hJ h2 h3 hS neg e) b h0 h1

/-- **Theorem A(iii) for the finite chains with Δ = cos πα, 1/2 < α < 1**, in the parameters b, z of the chain itself, without a
premise.  l, T, H solve (4.22) at the angle 1-α, and p(b,z) = P(1-α,-b,z).  The assertions are those of `theorem_A_iii_easyPlane`
for the solution at the angle 1-α and the parameters (-b,z), with e = -4π sin(π(1-α)) Σ_j σ_j∫K_{A_j}ρ_j = -p_b. -/
theorem theorem_A_iii_easyPlane_large {α Δ : ℝ} (h2 : 1/2 < α) (h3 : α < 1) (hΔ : Δ = Real.cos (π * α))
    {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) {e : Boundary}
    (B : ∀ n, JointBasis J h Δ e n) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) :
    (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) ∧
    ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z →
      ∀ ρ : ℕ → ℝ → ℝ, ρ = rhoP (1-α) z (l (-b) z) (T (-b) z) →
      -- the equilibrium solution is unique
      (∀ l' T' H', Equil (1-α) (-b) z l' T' H' →
        ∀ j, 1 ≤ j → Reached (1-α) j → l' j = l (-b) z j ∧ T' j = T (-b) z j ∧ H' j = H (-b) z j) ∧
      HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, ρ j x) ν ∧
      -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = -4π sin(π(1-α)) Σ_j σ_j∫K_{A_j}ρ_j, ν = Σ_j u_j∫ρ_j
      (∃ S en : ℝ, YYSumsP (1-α) (T (-b) z) ρ S (-en) ν ∧
        HasDerivAt (fun b => pressP (1-α) (-b) z (l (-b) z)) (-en) b ∧
        pressP (1-α) (-b) z (l (-b) z) = S - b * en + z * (ν - 1 / 2) ∧
        ChainLimits B b z ν (pressP (1-α) (-b) z (l (-b) z)) en) ∧
      -- the Yang–Yang principle
      CompetesP (1-α) (T (-b) z) ρ ∧
      ∀ T' ρ', CompetesP (1-α) T' ρ' → ∃ S' e' ν' : ℝ, YYSumsP (1-α) T' ρ' S' (-e') ν' ∧
        S' - b * e' + z * (ν' - 1 / 2) ≤ pressP (1-α) (-b) z (l (-b) z) ∧
        (S' - b * e' + z * (ν' - 1 / 2) = pressP (1-α) (-b) z (l (-b) z) ↔
          ∀ j, Listed (1-α) j → totP (1-α) T' j =ᵐ[volume] totP (1-α) (T (-b) z) j ∧ ρ' j =ᵐ[volume] ρ j) :=
  Main.theorem_A_iii_easyPlane_large h2 h3 hS hΔ B (hP_large hJ h2 h3 hΔ hS e) b h0 h1

end Limits

#print axioms press_turn
#print axioms hP_isotropic
#print axioms hP_easyAxis
#print axioms hP_easyPlane
#print axioms hP_large
#print axioms theorem_A_iii_isotropic
#print axioms theorem_A_iii_easyAxis
#print axioms theorem_A_iii_easyPlane
#print axioms theorem_A_iii_easyPlane_large
end XXZ.AnnalsGibbs.TBA.Bridge
end
