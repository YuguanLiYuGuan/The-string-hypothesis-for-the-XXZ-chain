import AnnalsGibbs.ClaudeTBASecE
import AnnalsGibbs.ClaudeTBAField
import AnnalsGibbs.ClaudeTBAPlaneTop

/-!
Theorem A(iii) in a fixed sector (01_statement.tex, l. 147-157, and Section 7.1).

For M_L/L → ν, 0 < ν ≤ 1/2, let z ≤ 0 be the field at which the equilibrium has the density ν.  Then
L⁻¹ log Tr_{N=M} e^{-b𝐇} → p - z(ν - 1/2) = S_YY - be, the energy per site concentrates at e under the conditional law, and the number of
equilibrium states is exp(L(S_YY + o(1))).  The function f_ν(b) = p - z(ν - 1/2) has the derivative p_b = -e, and it is the maximum of
S' - be' over the competitors of density ν, attained only at the equilibrium.

The derivative follows without differentiating z in b: f_ν(b') lies between f_ν(b) - e(b'-b) and f_ν(b) + p(b',z) - p(b,z).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

/-- **The terms from varying z cancel.**  Let P have a supporting plane at every point (b, ζ(b)) with the slopes -e(b) in b and m in z,
for the values ζ(c) of z.  Then P(b,ζ(b)) - ζ(b)m has at b₀ the same derivative -e(b₀) as P(·,ζ(b₀)). -/
theorem hasDerivAt_fixed {P : ℝ → ℝ → ℝ} {ζ e : ℝ → ℝ} {m : ℝ}
    (hs : ∀ b b' c, P b (ζ b) - (b' - b) * e b + (ζ c - ζ b) * m ≤ P b' (ζ c)) {b₀ : ℝ}
    (hb : HasDerivAt (fun b => P b (ζ b₀)) (-e b₀) b₀) : HasDerivAt (fun b => P b (ζ b) - ζ b * m) (-e b₀) b₀ := by
  have h1 : HasDerivAt (fun b => P b₀ (ζ b₀) - ζ b₀ * m - (b - b₀) * e b₀) (-e b₀) b₀ := by
    have h := (((hasDerivAt_id b₀).sub_const b₀).mul_const (e b₀)).const_sub (P b₀ (ζ b₀) - ζ b₀ * m)
    rwa [one_mul] at h
  have h2 : HasDerivAt (fun b => P b (ζ b₀) - ζ b₀ * m) (-e b₀) b₀ := hb.sub_const _
  rw [hasDerivAt_iff_isLittleO] at h1 h2 ⊢
  refine Asymptotics.IsLittleO.of_norm_left ?_
  have h3 := h1.norm_left.add h2.norm_left
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun b => ?_)) h3
  have a1 := hs b₀ b b
  have a2 := hs b b b₀
  rw [norm_norm, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [abs_le]
  simp only [smul_eq_mul, sub_self, zero_mul, sub_zero] at *
  constructor
  · have := neg_abs_le (P b₀ (ζ b₀) - ζ b₀ * m - (b - b₀) * e b₀ - (P b₀ (ζ b₀) - ζ b₀ * m) - (b - b₀) * -e b₀)
    have := abs_nonneg (P b (ζ b₀) - ζ b₀ * m - (P b₀ (ζ b₀) - ζ b₀ * m) - (b - b₀) * -e b₀)
    nlinarith
  · have := le_abs_self (P b (ζ b₀) - ζ b₀ * m - (P b₀ (ζ b₀) - ζ b₀ * m) - (b - b₀) * -e b₀)
    have := abs_nonneg (P b₀ (ζ b₀) - ζ b₀ * m - (b - b₀) * e b₀ - (P b₀ (ζ b₀) - ζ b₀ * m) - (b - b₀) * -e b₀)
    nlinarith

namespace Plane
variable {α : ℝ} {N : ℕ∞}

/-- Δ < 1: at prescribed density ν₀, with the field ζ(b) ≤ 0, the function P - z(ν₀ - 1/2) has the derivative -e in b. -/
theorem hasDerivAt_sector (hL : IsLen α N) {ν₀ : ℝ} {ζ : ℝ → ℝ} (h0 : ∀ b, ζ b ≤ 0) (h1 : ∀ b, nuE N α b (ζ b) = ν₀) (b : ℝ) :
    HasDerivAt (fun b => Pr α b (ζ b) - ζ b * (ν₀ - 1/2)) (-enE N α b (ζ b)) b := by
  refine hasDerivAt_fixed (P := Pr α) (ζ := ζ) (e := fun b => enE N α b (ζ b)) (fun b b' c => ?_)
    (variational hL b (z := ζ b) fun _ => h0 b).deriv_b
  have := Pr_subgradient hL b (ζ b) b' (ζ c) fun _ => h0 b
  rwa [h1 b] at this

/-- **The variational principle at prescribed density**, Δ < 1: S' - be' ≤ S_YY - be = P - z(ν₀ - 1/2) for every competitor of density
ν₀, with equality precisely at the equilibrium. -/
theorem sector_variational (hL : IsLen α N) {b z ν₀ : ℝ} (hz : N = ⊤ → z ≤ 0) (hν : nuE N α b z = ν₀) :
    entE N α b z - b * enE N α b z = Pr α b z - z * (ν₀ - 1/2) ∧ ∀ T ρ τ, Competitor α N T ρ τ → nuS α N ρ τ = ν₀ →
      entS N T ρ τ - b * enS α N ρ τ ≤ entE N α b z - b * enE N α b z ∧
      (entS N T ρ τ - b * enS α N ρ τ = entE N α b z - b * enE N α b z ↔
        ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → T j =ᵐ[volume] TE α b z j ∧ ρ j =ᵐ[volume] rhoE N α b z j ∧
          ((j:ℕ∞) = N → τ =ᵐ[volume] tauE N α b z)) := by
  have V := variational hL b (z := z) hz
  have h0 := V.value
  rw [hν] at h0
  refine ⟨by linarith, fun T ρ τ C h => ?_⟩
  have h1 := V.le T ρ τ C
  rw [h] at h1
  refine ⟨by linarith, ?_⟩
  rw [← V.eq_iff T ρ τ C, h]
  constructor <;> intro h2 <;> linarith

end Plane

section Axis
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} {s : X → ℝ} {a : ℕ → X → ℝ} {g : ℝ} {l T : ℝ → ℝ → ℕ → X → ℝ}

/-- The supporting plane of P at (b,z), z ≤ 0, for Δ ≥ 1. -/
theorem VariationalStatement.support (V : VariationalStatement μ s a g l T) (F : FieldStatement μ s a g l T) {z : ℝ} (hz : z ≤ 0)
    (b b' z' : ℝ) (hz' : z' ≤ 0) : pressureTBA μ s a g b (l z b) - (b' - b) * energyTBA μ a g (holes (l z b) (T z b)) (T z b) +
      (z' - z) * (densityTBA μ (holes (l z b) (T z b)) (T z b) - 1/2) ≤ pressureTBA μ s a g b' (l z' b') := by
  have h1 := F.pressure z hz b
  have h2 := V.le z' hz' b' _ _ (V.admissible z b)
  linarith

/-- Δ ≥ 1: at prescribed density ν₀, with the field ζ(b) ≤ 0, the function P - z(ν₀ - 1/2) has the derivative -e in b. -/
theorem VariationalStatement.deriv_sector (V : VariationalStatement μ s a g l T) (F : FieldStatement μ s a g l T) {ν₀ : ℝ} {ζ : ℝ → ℝ}
    (h0 : ∀ b, ζ b ≤ 0) (h1 : ∀ b, densityTBA μ (holes (l (ζ b) b) (T (ζ b) b)) (T (ζ b) b) = ν₀) (b : ℝ) :
    HasDerivAt (fun b => pressureTBA μ s a g b (l (ζ b) b) - ζ b * (ν₀ - 1/2))
      (-energyTBA μ a g (holes (l (ζ b) b) (T (ζ b) b)) (T (ζ b) b)) b := by
  refine hasDerivAt_fixed (P := fun b z => pressureTBA μ s a g b (l z b)) (ζ := ζ)
    (e := fun b => energyTBA μ a g (holes (l (ζ b) b) (T (ζ b) b)) (T (ζ b) b)) (fun b b' c => ?_) (V.deriv_b (ζ b) b)
  have := V.support F (h0 b) b b' (ζ c) (h0 c)
  rwa [h1 b] at this

/-- **The variational principle at prescribed density**, Δ ≥ 1. -/
theorem VariationalStatement.sector (V : VariationalStatement μ s a g l T) (F : FieldStatement μ s a g l T) {z : ℝ} (hz : z ≤ 0) {b ν₀ : ℝ}
    (hν : densityTBA μ (holes (l z b) (T z b)) (T z b) = ν₀) :
    entropyYY μ (holes (l z b) (T z b)) (T z b) - b * energyTBA μ a g (holes (l z b) (T z b)) (T z b) =
      pressureTBA μ s a g b (l z b) - z * (ν₀ - 1/2) ∧
    ∀ H' T', Competitor μ s H' T' → densityTBA μ H' T' = ν₀ →
      entropyYY μ H' T' - b * energyTBA μ a g H' T' ≤
        entropyYY μ (holes (l z b) (T z b)) (T z b) - b * energyTBA μ a g (holes (l z b) (T z b)) (T z b) ∧
      (entropyYY μ H' T' - b * energyTBA μ a g H' T' =
        entropyYY μ (holes (l z b) (T z b)) (T z b) - b * energyTBA μ a g (holes (l z b) (T z b)) (T z b) ↔
        ∀ j, 1 ≤ j → H' j =ᵐ[μ] holes (l z b) (T z b) j ∧ T' j =ᵐ[μ] T z b j) := by
  have h0 := F.pressure z hz b
  rw [hν] at h0
  refine ⟨by linarith, fun H' T' C h => ?_⟩
  have h1 := V.le z hz b H' T' C
  rw [h] at h1
  refine ⟨by linarith, ?_⟩
  rw [← V.eq_iff z hz b H' T' C, h]
  constructor <;> intro h2 <;> linarith
end Axis

namespace Chain
variable {J h hL hR Δ φ : ℝ} {per : Bool}

/-- **Theorem A(iii) in fixed sectors, Δ < 1.**  Assume at every rational angle 0 < α ≤ 1/2 that L⁻¹ log Z_L tends to the function P of
(4.27) for all b, z.  Let 0 < α ≤ 1/2, 0 < ν₀ ≤ 1/2 and M_L/L → ν₀.  There is exactly one z ≤ 0 with P_z(b,z) = ν₀ - 1/2.  The equilibrium
at (b,z) has the density ν₀, and the law conditioned on N = M_L has the entropy S_YY and the energy e per site, S_YY - be = P - z(ν₀ - 1/2). -/
theorem plane_sector (hJ : J ≠ 0) (hr : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z,
      Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)))
    {α : ℝ} {N : ℕ∞} (h0 : 0 < α) (h1 : α ≤ 1/2) (hN : Plane.IsLen α N) (B : ∀ n, EigBasis (bH J h hL hR (Real.cos (π * α)) φ per n))
    (b : ℝ) {ν₀ : ℝ} (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 1/2) {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν₀)) :
    ∃ z ≤ 0, HasDerivAt (fun z => Plane.Pr α b z) (ν₀ - 1/2) z ∧
      (∀ z' ≤ 0, HasDerivAt (fun z => Plane.Pr α b z) (ν₀ - 1/2) z' → z' = z) ∧ Plane.nuE N α b z = ν₀ ∧
      Plane.entE N α b z - b * Plane.enE N α b z = Plane.Pr α b z - z * (ν₀ - 1/2) ∧
      SectorLaw B M b (Plane.entE N α b z) (Plane.enE N α b z) := by
  obtain ⟨z, ⟨hz, hd⟩, hu⟩ := Plane.exists_unique_field hN b hν0 hν1
  have V := Plane.variational hN b (z := z) fun _ => hz
  have e1 : Plane.nuE N α b z = ν₀ := by have := V.deriv_z.unique hd; linarith
  have hP : ∀ b z, Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) := fun b z =>
    pressure_all hJ h hL hR φ per (fun α a1 a2 a3 => hr α a1 a2 a3 b z) h0 h1
  have e2 := V.value
  rw [e1] at e2
  exact ⟨z, hz, hd, fun z' h2 h3 => hu z' ⟨h2, h3⟩, e1, by linarith,
    sector_law B hP V.deriv_b hd hν0 (by linarith) hM e2⟩

section Axis
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} {s : X → ℝ} {a : ℕ → X → ℝ} {g : ℝ} {l T : ℝ → ℝ → ℕ → X → ℝ}

theorem axis_sector (V : VariationalStatement μ s a g l T) (F : FieldStatement μ s a g l T)
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (pressureTBA μ s a g b (l z b))))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b : ℝ) {ν₀ : ℝ} (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 1/2) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν₀)) :
    ∃ z ≤ 0, HasDerivAt (fun z => pressureTBA μ s a g b (l z b)) (ν₀ - 1/2) z ∧
      (∀ z' ≤ 0, HasDerivAt (fun z => pressureTBA μ s a g b (l z b)) (ν₀ - 1/2) z' → z' = z) ∧
      densityTBA μ (holes (l z b) (T z b)) (T z b) = ν₀ ∧
      entropyYY μ (holes (l z b) (T z b)) (T z b) - b * energyTBA μ a g (holes (l z b) (T z b)) (T z b) =
        pressureTBA μ s a g b (l z b) - z * (ν₀ - 1/2) ∧
      SectorLaw B M b (entropyYY μ (holes (l z b) (T z b)) (T z b)) (energyTBA μ a g (holes (l z b) (T z b)) (T z b)) := by
  obtain ⟨z, ⟨hz, hd⟩, hu⟩ := F.field b ν₀ hν0 hν1
  have e1 : densityTBA μ (holes (l z b) (T z b)) (T z b) = ν₀ := by have := (F.deriv_z z hz b).unique hd; linarith
  have e2 := F.pressure z hz b
  rw [e1] at e2
  exact ⟨z, hz, hd, fun z' h2 h3 => hu z' ⟨h2, h3⟩, e1, by linarith,
    sector_law B hP (V.deriv_b z b) hd hν0 (by linarith) hM e2⟩
end Axis

/-- **Theorem A(iii) in fixed sectors, Δ = 1**: the same if L⁻¹ log Z_L tends to the function (4.8) of the solution of (4.2)-(4.4). -/
theorem isotropic_sector {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per 1 b z) atTop
      (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b))))
    (B : ∀ n, EigBasis (bH J h hL hR 1 φ per n)) (b : ℝ) {ν₀ : ℝ} (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 1/2) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν₀)) :
    let P := fun z => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)
    let S := fun z => entropyYY volume (holes (l z b) (T z b)) (T z b)
    let e := fun z => energyTBA volume (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 (holes (l z b) (T z b)) (T z b)
    ∃ z ≤ 0, HasDerivAt P (ν₀ - 1/2) z ∧ (∀ z' ≤ 0, HasDerivAt P (ν₀ - 1/2) z' → z' = z) ∧
      densityTBA volume (holes (l z b) (T z b)) (T z b) = ν₀ ∧ S z - b * e z = P z - z * (ν₀ - 1/2) ∧ SectorLaw B M b (S z) (e z) :=
  axis_sector (prop_4_3_isotropic hl hT) (field_isotropic hl hT) hP B b hν0 hν1 hM

/-- **Theorem A(iii) in fixed sectors, Δ > 1**, with the same statement on the circle. -/
theorem easyAxis_sector (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop
      (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b : ℝ) {ν₀ : ℝ} (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 1/2) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν₀)) :
    let P := fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)
    let S := fun z => entropyYY volume (holes (l z b) (T z b)) (T z b)
    let e := fun z => energyTBA volume (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) (holes (l z b) (T z b)) (T z b)
    ∃ z ≤ 0, HasDerivAt P (ν₀ - 1/2) z ∧ (∀ z' ≤ 0, HasDerivAt P (ν₀ - 1/2) z' → z' = z) ∧
      densityTBA volume (holes (l z b) (T z b)) (T z b) = ν₀ ∧ S z - b * e z = P z - z * (ν₀ - 1/2) ∧ SectorLaw B M b (S z) (e z) :=
  axis_sector (prop_4_3_easyAxis hΔ hl hT) (field_easyAxis hΔ hl hT) hP B b hν0 hν1 hM

end Chain

#print axioms Plane.hasDerivAt_sector
#print axioms Plane.sector_variational
#print axioms VariationalStatement.deriv_sector
#print axioms VariationalStatement.sector
#print axioms Chain.plane_sector
#print axioms Chain.isotropic_sector
#print axioms Chain.easyAxis_sector

end XXZ.AnnalsGibbs.TBA
end
