import Bridge.Uncond
import AnnalsGibbs.ClaudeTBAGapB15
import AnnalsGibbs.ClaudeTBAGapD20
import AnnalsGibbs.ClaudeTBAGapD22

/-!
Section 7.1 for the finite chains, without a premise (14_limits.tex, l. 1-32 and 67-74; 01_statement.tex, l. 23-38, 122-127 and
157-160; 01_introduction.tex, l. 76-78).

The theorems of `ClaudeTBAGapD4`, `ClaudeTBAGapD7`, `ClaudeTBAGapD9` assume p = P, that is L⁻¹ log Z_L(b,z) → P(b,z) for all real
b and z.  `Bridge.Uncond` proves this for Δ ≥ 0, and Δ ↦ -Δ gives the other sign.  `Section71 B P ν e S` collects what follows for
the chain with any real J ≠ 0, h, boundary terms and joint eigenbases of 𝐇 and N, at all real (b,z):

* `thermo_isotropic`, `thermo_easyAxis`, `thermo_easyPlane`: Δ = 1, Δ > 1 and Δ = cos πα, 0 < α ≤ 1/2;
* `thermo_isotropic_neg`, `thermo_easyAxis_neg`, `thermo_easyPlane_large`: Δ = -1, Δ < -1 and Δ = cos πα, 1/2 ≤ α < 1, with the
  equilibrium functions at (-b,z) and the energy -e;
* `pressure_angle`: p, p_b, p_z are continuous in (α,b,z).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Chain

variable {J h hL hR Δ φ : ℝ} {per : Bool}

/-- The number of equilibrium states in the full ensemble (14_limits.tex, l. 67-74): there is ε_L ↓ 0 such that for every
ε'_L → 0 with ε'_L ≥ ε_L the vectors with |E/L - e|, |N/L - ν| ≤ ε'_L have the probability exp(-L(S + o(1))) uniformly, and every
event of probability tending to one contains exp(L(S + o(1))) of them. -/
def Counted (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b z ν e S : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ ε' : ℕ → ℝ, Tendsto ε' atTop (𝓝 0) → (∀ᶠ n in atTop, ε n ≤ ε' n) →
    (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ i,
      max |(B n).E i / (n+2 : ℕ) - e| |((B n).M i : ℝ) / (n+2 : ℕ) - ν| ≤ ε' n →
        |Real.log (((B n).law b z).real {i}) / (n+2 : ℕ) + S| ≤ η n) ∧
    ∀ G : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (G n)) atTop (𝓝 1) →
      Tendsto (fun n => ((B n).law b z).real (G n ∩ {i | max |(B n).E i / (n+2 : ℕ) - e|
        |((B n).M i : ℝ) / (n+2 : ℕ) - ν| ≤ ε' n})) atTop (𝓝 1) ∧
      Tendsto (fun n => Real.log ({i | i ∈ G n ∧ max |(B n).E i / (n+2 : ℕ) - e|
        |((B n).M i : ℝ) / (n+2 : ℕ) - ν| ≤ ε' n}.ncard : ℝ) / (n+2 : ℕ)) atTop (𝓝 S)

/-- The number of equilibrium states in the sector N = M_L (14_limits.tex, l. 67-74), with windows of the energy per site that
shrink slowly. -/
def SectorCounted (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (M : ℕ → ℕ) (b S e : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ ε' : ℕ → ℝ, Tendsto ε' atTop (𝓝 0) → (∀ᶠ n in atTop, ε n ≤ ε' n) →
    (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ i, (B n).M i = M n → |(B n).E i / (n+2 : ℕ) - e| ≤ ε' n →
      |Real.log (((B n).secLaw b (M n)).real {i}) / (n+2 : ℕ) + S| ≤ η n) ∧
    ∀ G : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).secLaw b (M n)).real (G n)) atTop (𝓝 1) →
      Tendsto (fun n => ((B n).secLaw b (M n)).real (G n ∩ {i | |(B n).E i / (n+2 : ℕ) - e| ≤ ε' n})) atTop (𝓝 1) ∧
      Tendsto (fun n => Real.log ({i | (B n).M i = M n ∧ i ∈ G n ∧ |(B n).E i / (n+2 : ℕ) - e| ≤ ε' n}.ncard : ℝ) / (n+2 : ℕ))
        atTop (𝓝 S)

/-- The conclusions of Section 7.1 for the chain with the joint eigenbases B_L and the equilibrium functions P, ν, e, S of the
half plane z ≤ 0. -/
structure Section71 (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (P ν e S : ℝ → ℝ → ℝ) : Prop where
  /-- e = -P_b, ν - 1/2 = P_z, P = S - be + z(ν - 1/2) for z ≤ 0, and each density in (0,1/2] belongs to one z ≤ 0 -/
  eqFun : EqFun P ν e S
  /-- the first formula of (1.7): L⁻¹ log Z_L → P -/
  pressure : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z))
  /-- N/L and E/L concentrate exponentially, and their means converge -/
  full : ∀ b z, Concentrated B b z (if z ≤ 0 then ν b z else 1 - ν b (-z)) (e b (-|z|))
  /-- the scaled logarithmic moment generating functions of N and E -/
  mgf : ∀ b z δ,
    Tendsto (fun n => Real.log (∫ i, Real.exp (δ * (((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2)) ∂((B n).law b z)) / ((n+2 : ℕ):ℝ)) atTop
      (𝓝 (P b (z+δ) - P b z)) ∧
    Tendsto (fun n => Real.log (∫ i, Real.exp (δ * (B n).E i) ∂((B n).law b z)) / ((n+2 : ℕ):ℝ)) atTop (𝓝 (P (b-δ) z - P b z))
  /-- exp(L(S + o(1))) equilibrium states in the full ensemble -/
  count : ∀ b z, Counted B b z (if z ≤ 0 then ν b z else 1 - ν b (-z)) (e b (-|z|)) (S b (-|z|))
  /-- the law conditioned on N = M_L, M_L/L → ν₀, for every density 0 < ν₀ < 1: the third formula of (1.7), the energy, and the
  number of equilibrium states -/
  sector : ∀ b ν₀ : ℝ, 0 < ν₀ → ν₀ < 1 → ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν₀) →
    ∃ z ≤ 0, HasDerivAt (fun z => P b z) (min ν₀ (1 - ν₀) - 1/2) z ∧
      (∀ z' ≤ 0, HasDerivAt (fun z => P b z) (min ν₀ (1 - ν₀) - 1/2) z' → z' = z) ∧ ν b z = min ν₀ (1 - ν₀) ∧
      S b z - b * e b z = P b z - z * (min ν₀ (1 - ν₀) - 1/2) ∧ SectorLaw B M b (S b z) (e b z) ∧
      SectorCounted B M b (S b z) (e b z)
  /-- the Gibbs state e^{-βH}/Tr e^{-βH} of the Hamiltonian (1.1), b = -Jβ/2 and z = -βh: the energy per site -/
  physical : ∀ β : ℝ, let b := -J * β / 2
    let z := -β * h
    let ν₁ := if z ≤ 0 then ν b z else 1 - ν b (-z)
    (∀ n i, (B n).wt b z i = Real.exp (-β * physE J h (B n) i)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ((B n).law b z).real
      {i | ε ≤ |physE J h (B n) i / (n+2 : ℕ) - (-J * e b (-|z|) / 2 + h * (ν₁ - 1/2))|} ≤ 4 * Real.exp (-(c * (n+2 : ℕ)))) ∧
    Tendsto (fun n => (∫ i, physE J h (B n) i ∂((B n).law b z)) / (n+2 : ℕ)) atTop (𝓝 (-J * e b (-|z|) / 2 + h * (ν₁ - 1/2)))
  /-- at (b,z) ≠ (0,0) the Gibbs law is carried by o(2^L) eigenvectors -/
  carrier : ∀ b z : ℝ, ¬ (b = 0 ∧ z = 0) → ∃ A : ∀ n, Set (Conf (n+2)),
    Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧ Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0)

/-- Section 7.1 from the equilibrium functions, p = P and S < log 2 away from (0,0). -/
theorem section71 {P ν e S : ℝ → ℝ → ℝ} (Q : EqFun P ν e S) (hJ : J ≠ 0)
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z)))
    (hS : ∀ b, ∀ z ≤ 0, ¬ (b = 0 ∧ z = 0) → S b z < Real.log 2) (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) :
    Section71 B P ν e S where
  eqFun := Q
  pressure := hP
  full := Q.concentrated hJ hP B
  mgf := mgf_limits hP B
  count b z := by
    refine (Q.concentrated hJ hP B b z).count (hP b z) ?_
    by_cases hz : z ≤ 0
    · rw [ite_eq_left hz, abs_of_nonpos hz, neg_neg, Q.value b z hz]; ring
    · have hz' : -z ≤ 0 := by linarith
      rw [ite_eq_right hz, abs_of_pos (not_le.1 hz), ← pressure_even_eq hJ hP b z, Q.value b (-z) hz']; ring
  sector b ν₀ h0 h1 M hM := by
    obtain ⟨z, hz, h2, h3, h4, h5, h6⟩ := Q.sector hJ hP B b h0 h1 hM
    exact ⟨z, hz, h2, h3, h4, h5, h6, h6.count_slow (secZ_pos_ev B b h1 hM)⟩
  physical β := by
    obtain ⟨h1, -, h2, h3⟩ := Q.physical hJ hP B β
    exact ⟨h1, h2, h3⟩
  carrier b z hne := Q.carrier hJ hP B (hS b (-|z|) (neg_nonpos.2 (abs_nonneg z)) fun h => hne ⟨h.1, by simpa using h.2⟩)

/-- Section 7.1 at Δ from p = P at -Δ, with the equilibrium functions at (-b,z) (01_statement.tex, l. 32-38). -/
theorem section71_neg {P ν e S : ℝ → ℝ → ℝ} (Q : EqFun P ν e S) (hJ : J ≠ 0)
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per (-Δ) b z) atTop (𝓝 (P b z)))
    (hS : ∀ b, ∀ z ≤ 0, ¬ (b = 0 ∧ z = 0) → S b z < Real.log 2) (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) :
    Section71 B (fun b z => P (-b) z) (fun b z => ν (-b) z) (fun b z => -e (-b) z) (fun b z => S (-b) z) :=
  section71 Q.neg hJ (pressure_neg hJ hP) (fun b z hz hne => hS (-b) z hz fun h => hne ⟨neg_eq_zero.1 h.1, h.2⟩) B

section Chains
variable (hJ : J ≠ 0)
include hJ

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
include hl hT

/-- **Section 7.1 for the finite chains with Δ = 1.** -/
theorem thermo_isotropic (B : ∀ n, EigBasis (bH J h hL hR 1 φ per n)) :
    Section71 B (fun b z => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (fun b z => densityTBA volume (holes (l z b) (T z b)) (T z b))
      (fun b z => energyTBA volume (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 (holes (l z b) (T z b)) (T z b))
      (fun b z => entropyYY volume (holes (l z b) (T z b)) (T z b)) :=
  section71 (eqFun_isotropic hl hT) hJ (limit_isotropic hJ h hL hR φ per hl)
    (fun b _ hz hne => entropy_lt_isotropic hl hT b hz hne) B

/-- **Section 7.1 for the finite chains with Δ = -1.** -/
theorem thermo_isotropic_neg (B : ∀ n, EigBasis (bH J h hL hR (-1) φ per n)) :
    Section71 B (fun b z => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 (-b) (l z (-b)))
      (fun b z => densityTBA volume (holes (l z (-b)) (T z (-b))) (T z (-b)))
      (fun b z => -energyTBA volume (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 (holes (l z (-b)) (T z (-b))) (T z (-b)))
      (fun b z => entropyYY volume (holes (l z (-b)) (T z (-b))) (T z (-b))) :=
  section71_neg (eqFun_isotropic hl hT) hJ (by rw [neg_neg]; exact limit_isotropic hJ h hL hR φ per hl)
    (fun b _ hz hne => entropy_lt_isotropic hl hT b hz hne) B

end Isotropic

section EasyAxis
variable {D : ℝ} (hD : 1 < D) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh D)) (Real.sinh (Real.arcosh D)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh D)) (fun j x => fill (l z b j x)) (T z b))
include hD hl hT

/-- **Section 7.1 for the finite chains with Δ > 1.** -/
theorem thermo_easyAxis (B : ∀ n, EigBasis (bH J h hL hR D φ per n)) :
    Section71 B (fun b z => pressureTBA volume (sCirc (Real.arcosh D)) (fun j => aCirc (j * Real.arcosh D))
        (Real.sinh (Real.arcosh D)) b (l z b)) (fun b z => densityTBA volume (holes (l z b) (T z b)) (T z b))
      (fun b z => energyTBA volume (fun j => aCirc (j * Real.arcosh D)) (Real.sinh (Real.arcosh D))
        (holes (l z b) (T z b)) (T z b))
      (fun b z => entropyYY volume (holes (l z b) (T z b)) (T z b)) :=
  section71 (eqFun_easyAxis hD hl hT) hJ (limit_easyAxis hJ h hL hR φ per hD hl)
    (fun b _ hz hne => entropy_lt_easyAxis hD hl hT b hz hne) B

/-- **Section 7.1 for the finite chains with the anisotropy -Δ, Δ > 1.** -/
theorem thermo_easyAxis_neg (B : ∀ n, EigBasis (bH J h hL hR (-D) φ per n)) :
    Section71 B (fun b z => pressureTBA volume (sCirc (Real.arcosh D)) (fun j => aCirc (j * Real.arcosh D))
        (Real.sinh (Real.arcosh D)) (-b) (l z (-b))) (fun b z => densityTBA volume (holes (l z (-b)) (T z (-b))) (T z (-b)))
      (fun b z => -energyTBA volume (fun j => aCirc (j * Real.arcosh D)) (Real.sinh (Real.arcosh D))
        (holes (l z (-b)) (T z (-b))) (T z (-b)))
      (fun b z => entropyYY volume (holes (l z (-b)) (T z (-b))) (T z (-b))) :=
  section71_neg (eqFun_easyAxis hD hl hT) hJ (by rw [neg_neg]; exact limit_easyAxis hJ h hL hR φ per hD hl)
    (fun b _ hz hne => entropy_lt_easyAxis hD hl hT b hz hne) B

end EasyAxis

section EasyPlane
variable {α : ℝ} {N : ℕ∞}

/-- **Section 7.1 for the finite chains with Δ = cos πα, 0 < α ≤ 1/2**, α rational or not. -/
theorem thermo_easyPlane (hN : Plane.IsLen α N) (B : ∀ n, EigBasis (bH J h hL hR (Real.cos (π * α)) φ per n)) :
    Section71 B (Plane.Pr α) (Plane.nuE N α) (Plane.enE N α) (Plane.entE N α) :=
  section71 (eqFun_plane hN) hJ (limit_easyPlane hJ h hL hR φ per hN.pos hN.le_half)
    (fun b _ hz hne => Plane.entropy_lt hN b hz hne) B

/-- **Section 7.1 for the finite chains with Δ = cos πα, 1/2 ≤ α < 1**, with the functions for 1-α at (-b,z). -/
theorem thermo_easyPlane_large (hN : Plane.IsLen (1-α) N) (B : ∀ n, EigBasis (bH J h hL hR (Real.cos (π * α)) φ per n)) :
    Section71 B (fun b z => Plane.Pr (1-α) (-b) z) (fun b z => Plane.nuE N (1-α) (-b) z) (fun b z => -Plane.enE N (1-α) (-b) z)
      (fun b z => Plane.entE N (1-α) (-b) z) :=
  section71_neg (eqFun_plane hN) hJ
    (by
      rw [show -Real.cos (π * α) = Real.cos (π * (1-α)) by rw [show π * (1-α) = π - π * α by ring, Real.cos_pi_sub]]
      exact limit_easyPlane hJ h hL hR φ per hN.pos hN.le_half)
    (fun b _ hz hne => Plane.entropy_lt hN b hz hne) B

end EasyPlane

end Chains

/-- **The pressure of the chain and its derivatives are continuous in the anisotropy** (08_easyplane.tex, l. 451-454): for
Δ = cos πα, 0 < α ≤ 1/2, p = P of (4.27), p_b and p_z exist at all real b, z, and p, p_b, p_z are jointly continuous in
(α,b,z). -/
theorem pressure_angle : (∀ α b z, 0 < α → α ≤ 1/2 → press (Real.cos (π * α)) b z = Plane.Pr α b z ∧
      DifferentiableAt ℝ (fun b => press (Real.cos (π * α)) b z) b ∧
      DifferentiableAt ℝ (fun z => press (Real.cos (π * α)) b z) z) ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ => press (Real.cos (π * q.1)) q.2.1 q.2.2) {q | 0 < q.1 ∧ q.1 ≤ 1/2} ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ => deriv (fun b => press (Real.cos (π * q.1)) b q.2.2) q.2.1) {q | 0 < q.1 ∧ q.1 ≤ 1/2} ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ => deriv (fun z => press (Real.cos (π * q.1)) q.2.1 z) q.2.2) {q | 0 < q.1 ∧ q.1 ≤ 1/2} :=
  press_derivatives.2 fun _ h0 h1 _ b z => (press_eq _ b z).trans (pressure_easyPlane h0 h1 b z)

#print axioms section71
#print axioms section71_neg
#print axioms thermo_isotropic
#print axioms thermo_isotropic_neg
#print axioms thermo_easyAxis
#print axioms thermo_easyAxis_neg
#print axioms thermo_easyPlane
#print axioms thermo_easyPlane_large
#print axioms pressure_angle
end XXZ.AnnalsGibbs.TBA.Bridge
end
