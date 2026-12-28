import AnnalsGibbs.ClaudeTBAGapD3
import AnnalsGibbs.ClaudeTBAPlaneX
import AnnalsGibbs.ClaudeTBASecF

/-!
Theorem A(iii) in the original parameters (01_statement.tex, l. 23-38, 122-127, 157-160).  The equilibrium functions P, ν, e,
S_YY of (b,z) are given for Δ ≥ 0 and z ≤ 0.  The conjugation with ∏_{2|j} σ_j^z carries them to every negative Δ, with b
replaced by -b and e by -e; the twist φ + πL that appears on the way depends on L, which does not matter for the pressure.  Spin
reversal carries them to z > 0, with ν replaced by 1 - ν, and to sectors with a limiting density in (1/2,1).  Hence for all real
Δ, b, z, all J ≠ 0, all boundary terms and all densities in (0,1), N/L, E/L and the physical energy per site concentrate at the
values of the equilibrium solution at the transformed parameters, in the full ensemble and in the sectors.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Chain

/-! ### The equilibrium functions -/

/-- Functions of (b,z) with e = -P_b, ν - 1/2 = P_z and P = S - be + z(ν - 1/2) for z ≤ 0, such that for every b and 0 < ν₀ ≤
1/2 there is exactly one z ≤ 0 with P_z(b,z) = ν₀ - 1/2. -/
structure EqFun (P ν e S : ℝ → ℝ → ℝ) : Prop where
  deriv_b : ∀ b, ∀ z ≤ 0, HasDerivAt (fun b => P b z) (-e b z) b
  deriv_z : ∀ b, ∀ z ≤ 0, HasDerivAt (fun z => P b z) (ν b z - 1/2) z
  value : ∀ b, ∀ z ≤ 0, P b z = S b z - b * e b z + z * (ν b z - 1/2)
  field : ∀ b ν₀, 0 < ν₀ → ν₀ ≤ 1/2 → ∃! z, z ≤ 0 ∧ HasDerivAt (fun z => P b z) (ν₀ - 1/2) z

/-- The equilibrium functions of (4.27)-(4.34) for Δ = cos πα, 0 < α ≤ 1/2. -/
theorem eqFun_plane {α : ℝ} {N : ℕ∞} (hN : Plane.IsLen α N) :
    EqFun (Plane.Pr α) (Plane.nuE N α) (Plane.enE N α) (Plane.entE N α) where
  deriv_b b _ hz := (Plane.variational hN b fun _ => hz).deriv_b
  deriv_z b _ hz := (Plane.variational hN b fun _ => hz).deriv_z
  value b _ hz := (Plane.variational hN b fun _ => hz).value
  field b _ h0 h1 := Plane.exists_unique_field hN b h0 h1

section Axis
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} {s : X → ℝ} {a : ℕ → X → ℝ} {g : ℝ} {l T : ℝ → ℝ → ℕ → X → ℝ}

theorem eqFun_axis (V : VariationalStatement μ s a g l T) (F : FieldStatement μ s a g l T) :
    EqFun (fun b z => pressureTBA μ s a g b (l z b)) (fun b z => densityTBA μ (holes (l z b) (T z b)) (T z b))
      (fun b z => energyTBA μ a g (holes (l z b) (T z b)) (T z b)) (fun b z => entropyYY μ (holes (l z b) (T z b)) (T z b)) where
  deriv_b b z _ := V.deriv_b z b
  deriv_z b z hz := F.deriv_z z hz b
  value b z hz := F.pressure z hz b
  field b ν₀ h0 h1 := F.field b ν₀ h0 h1

end Axis

/-- The equilibrium functions of (4.2)-(4.10) at Δ = 1. -/
theorem eqFun_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b)) :
    EqFun (fun b z => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2)))
        1 b (l z b)) (fun b z => densityTBA volume (holes (l z b) (T z b)) (T z b))
      (fun b z => energyTBA volume (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 (holes (l z b) (T z b)) (T z b))
      (fun b z => entropyYY volume (holes (l z b) (T z b)) (T z b)) :=
  eqFun_axis (prop_4_3_isotropic hl hT) (field_isotropic hl hT)

/-- The equilibrium functions of (4.2)-(4.10) for Δ > 1. -/
theorem eqFun_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) :
    EqFun (fun b z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ))
        b (l z b)) (fun b z => densityTBA volume (holes (l z b) (T z b)) (T z b))
      (fun b z => energyTBA volume (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) (holes (l z b) (T z b))
        (T z b))
      (fun b z => entropyYY volume (holes (l z b) (T z b)) (T z b)) :=
  eqFun_axis (prop_4_3_easyAxis hΔ hl hT) (field_easyAxis hΔ hl hT)

/-- (Δ, b, e) is replaced by (-Δ, -b, -e). -/
theorem EqFun.neg {P ν e S : ℝ → ℝ → ℝ} (Q : EqFun P ν e S) :
    EqFun (fun b z => P (-b) z) (fun b z => ν (-b) z) (fun b z => -e (-b) z) (fun b z => S (-b) z) where
  deriv_b b z hz := by
    have h1 := (Q.deriv_b (-b) z hz).comp b (hasDerivAt_neg b)
    have e1 : -e (-b) z * -1 = - -e (-b) z := by ring
    rw [e1] at h1
    exact h1
  deriv_z b z hz := Q.deriv_z (-b) z hz
  value b z hz := by rw [Q.value (-b) z hz]; ring
  field b ν₀ h0 h1 := Q.field (-b) ν₀ h0 h1

/-! ### Negative Δ -/

/-- **The pressure for the opposite sign of Δ** (01_statement.tex, l. 32-38): p(b,z) at Δ is p(-b,z) at -Δ, for all boundary
terms and all J ≠ 0. -/
theorem pressure_neg {J h hL hR φ : ℝ} (hJ : J ≠ 0) {per : Bool} {Δ : ℝ} {P : ℝ → ℝ → ℝ}
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per (-Δ) b z) atTop (𝓝 (P b z))) (b z : ℝ) :
    Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P (-b) z)) := by
  have h1 := pressure_boundary (φ := fun _ => φ) hJ (neg_ne_zero.2 hJ) h hL hR (fun n => φ + π * (n+2 : ℕ)) per (hP (-b) z)
  refine h1.congr fun n => ?_
  unfold freeE
  rw [← Zp_reflect hJ]

/-! ### All fields and all sectors -/

section All
variable {P ν e S : ℝ → ℝ → ℝ} (Q : EqFun P ν e S) {J h hL hR Δ φ : ℝ} {per : Bool}
include Q

/-- **The full ensemble at every real (b,z).** If L⁻¹ log Z_L tends to P, then N/L and E/L concentrate exponentially, at ν(b,z)
and e(b,z) for z ≤ 0 and at 1 - ν(b,-z) and e(b,-z) for z > 0. -/
theorem EqFun.concentrated (hJ : J ≠ 0) (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z)))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b z : ℝ) :
    Concentrated B b z (if z ≤ 0 then ν b z else 1 - ν b (-z)) (e b (-|z|)) := by
  by_cases hz : z ≤ 0
  · rw [ite_eq_left hz, abs_of_nonpos hz, neg_neg]
    have h1 := gibbs_concentration hP B (Q.deriv_b b z hz) (Q.deriv_z b z hz)
    rwa [add_sub_cancel] at h1
  · have hz' : -z ≤ 0 := by linarith
    rw [ite_eq_right hz, abs_of_pos (not_le.1 hz)]
    have he : ∀ b z, P b (-z) = P b z := pressure_even_eq hJ hP
    have d1 : HasDerivAt (fun b => P b z) (-e b (-z)) b := by
      have h2 := Q.deriv_b b (-z) hz'
      rwa [show (fun b => P b (-z)) = fun b => P b z from funext fun b => he b z] at h2
    have d2 : HasDerivAt (fun z => P b z) (1/2 - ν b (-z)) z := by
      have h2 := (Q.deriv_z b (-z) hz').comp z (hasDerivAt_neg z)
      rw [show (ν b (-z) - 1/2) * -1 = 1/2 - ν b (-z) by ring] at h2
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun x => (he b x).symm)
    have h1 := gibbs_concentration hP B d1 d2
    rwa [show 1/2 + (1/2 - ν b (-z)) = 1 - ν b (-z) by ring] at h1

/-- **The fixed sectors for every density in (0,1).**  Let M_L/L → ν₀, 0 < ν₀ < 1.  There is exactly one z ≤ 0 with
P_z(b,z) = min(ν₀,1-ν₀) - 1/2, and the law conditioned on N = M_L has the entropy S and the energy e at (b,z). -/
theorem EqFun.sector (hJ : J ≠ 0) (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z)))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b : ℝ) {ν₀ : ℝ} (h0 : 0 < ν₀) (h1 : ν₀ < 1) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν₀)) :
    ∃ z ≤ 0, HasDerivAt (fun z => P b z) (min ν₀ (1 - ν₀) - 1/2) z ∧
      (∀ z' ≤ 0, HasDerivAt (fun z => P b z) (min ν₀ (1 - ν₀) - 1/2) z' → z' = z) ∧ ν b z = min ν₀ (1 - ν₀) ∧
      S b z - b * e b z = P b z - z * (min ν₀ (1 - ν₀) - 1/2) ∧ SectorLaw B M b (S b z) (e b z) := by
  have m0 : 0 < min ν₀ (1 - ν₀) := lt_min h0 (by linarith)
  have m1 : min ν₀ (1 - ν₀) ≤ 1/2 := by
    rcases le_total ν₀ (1/2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  obtain ⟨z, ⟨hz, hd⟩, hu⟩ := Q.field b _ m0 m1
  have e1 : ν b z = min ν₀ (1 - ν₀) := by have := (Q.deriv_z b z hz).unique hd; linarith
  have e2 := Q.value b z hz
  rw [e1] at e2
  refine ⟨z, hz, hd, fun z' h2 h3 => hu z' ⟨h2, h3⟩, e1, by linarith, ?_⟩
  have he : ∀ b z, P b (-z) = P b z := pressure_even_eq hJ hP
  rcases le_total ν₀ (1/2) with h2 | h2
  · rw [min_eq_left (by linarith)] at hd e2
    exact sector_law B hP (Q.deriv_b b z hz) hd h0 h1 hM e2
  · rw [min_eq_right (by linarith)] at hd e2
    have d1 : HasDerivAt (fun b => P b (-z)) (-e b z) b := by
      rw [show (fun b => P b (-z)) = fun b => P b z from funext fun b => he b z]
      exact Q.deriv_b b z hz
    have d2 : HasDerivAt (fun z => P b z) (ν₀ - 1/2) (-z) := by
      have hd' : HasDerivAt (fun z => P b z) (1 - ν₀ - 1/2) (- -z) := by rwa [neg_neg]
      have h3 := hd'.comp (-z) (hasDerivAt_neg (-z))
      rw [show (1 - ν₀ - 1/2) * -1 = ν₀ - 1/2 by ring] at h3
      exact h3.congr_of_eventuallyEq (Eventually.of_forall fun x => (he b x).symm)
    refine sector_law B hP d1 d2 h0 h1 hM ?_
    rw [he, e2]; ring

/-- **The physical Gibbs state** e^{-βH}/Tr e^{-βH}, for all real β and h: with b = -Jβ/2 and z = -βh the energy per site
concentrates at -Je/2 + h(ν-1/2). -/
theorem EqFun.physical (hJ : J ≠ 0) (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z)))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (β : ℝ) :
    let b := -J * β / 2
    let z := -β * h
    let ν₁ := if z ≤ 0 then ν b z else 1 - ν b (-z)
    (∀ n i, (B n).wt b z i = Real.exp (-β * physE J h (B n) i)) ∧ Concentrated B b z ν₁ (e b (-|z|)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ((B n).law b z).real
      {i | ε ≤ |physE J h (B n) i / (n+2 : ℕ) - (-J * e b (-|z|) / 2 + h * (ν₁ - 1/2))|} ≤ 4 * Real.exp (-(c * (n+2 : ℕ)))) ∧
    Tendsto (fun n => (∫ i, physE J h (B n) i ∂((B n).law b z)) / (n+2 : ℕ)) atTop
      (𝓝 (-J * e b (-|z|) / 2 + h * (ν₁ - 1/2))) := by
  intro b z ν₁
  have h1 := Q.concentrated hJ hP B b z
  exact ⟨fun n i => wt_phys hJ β (B n) i, h1, phys_energy h1⟩

/-- **Theorem A(iii) for the opposite sign of Δ.** Let P, ν, e, S be the equilibrium functions at -Δ and let p = P there.  At Δ
the limits of N/L and E/L in the full ensemble are ν(-b,z) and -e(-b,z) for z ≤ 0, and 1 - ν(-b,-z) and -e(-b,-z) for z > 0, and
a sector with M_L/L → ν₀, 0 < ν₀ < 1, has the entropy S(-b,z) and the energy -e(-b,z) at the unique z ≤ 0 with P_z(-b,z) =
min(ν₀,1-ν₀) - 1/2. -/
theorem EqFun.negative (hJ : J ≠ 0) (hP : ∀ b z, Tendsto (freeE J h hL hR φ per (-Δ) b z) atTop (𝓝 (P b z)))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) :
    (∀ b z, Concentrated B b z (if z ≤ 0 then ν (-b) z else 1 - ν (-b) (-z)) (-e (-b) (-|z|))) ∧
    ∀ b ν₀ : ℝ, 0 < ν₀ → ν₀ < 1 → ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν₀) →
      ∃ z ≤ 0, HasDerivAt (fun z => P (-b) z) (min ν₀ (1 - ν₀) - 1/2) z ∧
        (∀ z' ≤ 0, HasDerivAt (fun z => P (-b) z) (min ν₀ (1 - ν₀) - 1/2) z' → z' = z) ∧ ν (-b) z = min ν₀ (1 - ν₀) ∧
        S (-b) z - b * -e (-b) z = P (-b) z - z * (min ν₀ (1 - ν₀) - 1/2) ∧ SectorLaw B M b (S (-b) z) (-e (-b) z) :=
  ⟨Q.neg.concentrated hJ (pressure_neg hJ hP) B, fun b _ h0 h1 _ hM => Q.neg.sector hJ (pressure_neg hJ hP) B b h0 h1 hM⟩

end All

/-! ### Theorem A(iii) for the original anisotropy -/

/-- **The easy plane for both signs of Δ.** Assume p = P of (4.27) at every rational angle 0 < α ≤ 1/2, for one choice of the
boundary terms.  For 0 < α ≤ 1/2 the pressure at Δ = cos πα is P_α(b,z), and for 1/2 ≤ α < 1 it is P_{1-α}(-b,z).  The
conclusions of Theorem A(iii) hold with the equilibrium functions at the transformed parameters. -/
theorem plane_both {J h hL hR φ : ℝ} {per : Bool} (hJ : J ≠ 0) (hr : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z,
      Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z))) {α : ℝ} {N : ℕ∞} :
    (Plane.IsLen α N → EqFun (Plane.Pr α) (Plane.nuE N α) (Plane.enE N α) (Plane.entE N α) ∧
      ∀ b z, Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z))) ∧
    (Plane.IsLen (1-α) N → EqFun (fun b z => Plane.Pr (1-α) (-b) z) (fun b z => Plane.nuE N (1-α) (-b) z)
        (fun b z => -Plane.enE N (1-α) (-b) z) (fun b z => Plane.entE N (1-α) (-b) z) ∧
      ∀ b z, Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr (1-α) (-b) z))) := by
  refine ⟨fun hN => ⟨eqFun_plane hN, fun b z =>
    pressure_all hJ h hL hR φ per (fun α a1 a2 a3 => hr α a1 a2 a3 b z) hN.pos hN.le_half⟩, fun hN => ⟨(eqFun_plane hN).neg, ?_⟩⟩
  refine pressure_neg hJ fun b z => ?_
  rw [show -Real.cos (π * α) = Real.cos (π * (1-α)) by rw [show π * (1-α) = π - π * α by ring, Real.cos_pi_sub]]
  exact pressure_all hJ h hL hR φ per (fun α a1 a2 a3 => hr α a1 a2 a3 b z) hN.pos hN.le_half

#print axioms EqFun.neg
#print axioms pressure_neg
#print axioms EqFun.concentrated
#print axioms EqFun.sector
#print axioms EqFun.physical
#print axioms EqFun.negative
#print axioms plane_both

end XXZ.AnnalsGibbs.TBA.Chain
end
