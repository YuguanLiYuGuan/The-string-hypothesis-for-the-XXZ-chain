import AnnalsGibbs.ClaudeTBATayP4
import AnnalsGibbs.ClaudeTBAGapA10
import AnnalsGibbs.ClaudeTBAGapD18

/-!
p = P for the pressure p(b,z) = lim L⁻¹ log Z_L of (1.2) (07_thermal.tex:107-109, 08_easyplane.tex:320-325, 451-452).

The limit exists for all real Δ, b, z (`Chain.press_tendsto`), so that the theorems which identify it with the function P of the
equations need no hypothesis on convergence.  What they assume for p is that b ↦ p(b,z) is real analytic and that its
derivatives at b = 0 are the mixed derivatives in the first line of (3.19); the other hypotheses are the relations of the finite
chain for the fused transfer eigenvalues.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Chain
open Taylor Raw Column

/-- The limit of L⁻¹ log Z_L for periodic ends, J = 1 and no fields. -/
theorem press_lim (Δ b z : ℝ) : Tendsto (freeE 1 0 0 0 0 true Δ b z) atTop (𝓝 (press Δ b z)) :=
  press_tendsto one_ne_zero 0 0 0 (fun _ => 0) true Δ b z

/-- **p(b,z) = P(b,z) at Δ = 1 for every real b.**  For every n ≥ 1 let the fused transfer eigenvalues of n temperature pairs at
the field z have the properties `Column.FusionData` with reduced eigenvalues holomorphic in the displacements.  If b ↦ p(b,z) is
real analytic and satisfies the first line of (3.19), then it is the function (4.8). -/
theorem press_of_cumulant_isotropic {z : ℝ} {U : ∀ n, Set (Fin n → ℂ)} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ}
    (H : ∀ n, 1 ≤ n → FusionData phiR 1 z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    (hA : ∀ n, 1 ≤ n → ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n))
    (hp : AnalyticOnNhd ℝ (fun b => press 1 b z) univ)
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => press 1 b z + b) 0 : ℝ)) {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (b : ℝ) :
    press 1 b z = pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b) :=
  tendsto_nhds_unique (press_lim 1 b z)
    (freeE_of_cumulant_isotropic 0 0 0 0 true H hA (fun b => press_lim 1 b z) hp hC hl b)

/-- **p(b,z) = P(b,z) for Δ > 1 and every real b**, t = arcosh Δ, g = sinh t, with eigenvalues of period 2π; the first line of
(3.19) is that of p(b,z) + bΔ. -/
theorem press_of_cumulant_easyAxis {Δ z : ℝ} (hΔ : 1 < Δ) {U : ∀ n, Set (Fin n → ℂ)} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ}
    (H : ∀ n, 1 ≤ n → FusionData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    (hT : ∀ n, 1 ≤ n → ∀ lam ∈ U n, ∀ D, 1 ≤ D → ∀ y, T n D lam (y + 2 * π) = T n D lam y)
    (hA : ∀ n, 1 ≤ n → ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) (U n))
    (hp : AnalyticOnNhd ℝ (fun b => press Δ b z) univ)
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0)
        (Tr n) fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) =
      (iteratedDeriv n (fun b => press Δ b z + b * Δ) 0 : ℝ)) {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (b : ℝ) :
    press Δ b z = pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b
      (l b) :=
  tendsto_nhds_unique (press_lim Δ b z)
    (freeE_of_cumulant_easyAxis 0 0 0 0 true hΔ H hT hA (fun b => press_lim Δ b z) hp hC hl b)

/-- **p = P at Δ = 1 from the relations of the finite chain** (3.20)-(3.23) with the first bound of 07_thermal.tex:26, the first
line of (3.19), and the real analyticity of b ↦ p(b,z). -/
theorem press_of_chain_isotropic {z : ℝ} {ρ : ℕ → ℝ} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ}
    (H : ∀ n, 1 ≤ n → ChainData phiR 1 z (fun _ => 1) (fun _ => 0) (fun D y => D + |y.re|) (ρ n) (T n) (Tr n))
    (hp : AnalyticOnNhd ℝ (fun b => press 1 b z) univ)
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => press 1 b z + b) 0 : ℝ)) {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (b : ℝ) :
    press 1 b z = pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b) :=
  tendsto_nhds_unique (press_lim 1 b z)
    (freeE_of_chain_isotropic 0 0 0 0 true H (fun b => press_lim 1 b z) hp hC hl b)

/-- **p = P for Δ > 1 from the relations of the finite chain**, with eigenvalues of period 2π. -/
theorem press_of_chain_easyAxis {Δ z : ℝ} (hΔ : 1 < Δ) {ρ : ℕ → ℝ} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ}
    (H : ∀ n, 1 ≤ n → ChainData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0)
      (fun D _ => Real.exp (D * Real.arcosh Δ / 2)) (ρ n) (T n) (Tr n))
    (hT : ∀ n, 1 ≤ n → ∀ lam ∈ ball (0 : Fin n → ℂ) (ρ n), ∀ D, 1 ≤ D → ∀ y, T n D lam (y + 2 * π) = T n D lam y)
    (hp : AnalyticOnNhd ℝ (fun b => press Δ b z) univ)
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0) (Tr n)
          fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) = (iteratedDeriv n (fun b => press Δ b z + b * Δ) 0 : ℝ))
    {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (b : ℝ) :
    press Δ b z = pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b
      (l b) :=
  tendsto_nhds_unique (press_lim Δ b z)
    (freeE_of_chain_easyAxis 0 0 0 0 true hΔ H hT (fun b => press_lim Δ b z) hp hC hl b)

/-- **p = P at a rational angle α = p/s in (0,1/2]**, for every real b: (4.27) with the first line of (3.19), the data
`Plane.FusionP` of n temperature pairs and the real analyticity of b ↦ p(b,z). -/
theorem press_of_cumulant_rational {z α : ℝ} {N p : ℕ} (hC : Plane.Complete α N) (hp : Plane.Src.dimD α N * α = p)
    {U : ∀ n, Set (Fin n → ℂ)} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ}
    (H : ∀ n, 1 ≤ n → Plane.FusionP α N p z (fun _ => 1) (fun _ => 0) (U n) (T n) (Tr n))
    (hq : AnalyticOnNhd ℝ (fun b => press (Real.cos (π * α)) b z) univ)
    (hcum : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (Plane.LamP α (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * Real.sin (π * α) * β i)) =
      (iteratedDeriv n (fun b => press (Real.cos (π * α)) b z + b * Real.cos (π * α)) 0 : ℝ)) (b : ℝ) :
    press (Real.cos (π * α)) b z = Plane.Pr α b z :=
  tendsto_nhds_unique (press_lim (Real.cos (π * α)) b z)
    (freeE_of_cumulant_rational 0 0 0 0 true hC hp H (fun b => press_lim (Real.cos (π * α)) b z) hq hcum b)

/-- **p = P at every angle 0 < α ≤ 1/2, rational or not**: the premises of the previous theorem at the rational angles suffice,
because the pressure is Lipschitz in Δ. -/
theorem press_of_cumulant_easyPlane {z : ℝ}
    (hq : ∀ p s : ℕ, p.Coprime s → 0 < p → 2 * p ≤ s → AnalyticOnNhd ℝ (fun b => press (Real.cos (π * (p / s))) b z) univ)
    (H : ∀ p s N : ℕ, p.Coprime s → 0 < p → 2 * p ≤ s → Plane.Complete ((p:ℝ) / s) N → ∀ n, 1 ≤ n →
      ∃ (U : Set (Fin n → ℂ)) (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ),
        Plane.FusionP ((p:ℝ) / s) N p z (fun _ => 1) (fun _ => 0) U T Tr ∧
        mixed n (fun β : Fin n → ℂ => Complex.log
          (Plane.LamP ((p:ℝ) / s) (fun _ => 1) (fun _ => 0) Tr fun i => 2 * Complex.I * Real.sin (π * (p / s)) * β i)) =
            (iteratedDeriv n (fun b => press (Real.cos (π * (p / s))) b z + b * Real.cos (π * (p / s))) 0 : ℝ))
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b : ℝ) :
    press (Real.cos (π * α)) b z = Plane.Pr α b z :=
  tendsto_nhds_unique (press_lim (Real.cos (π * α)) b z)
    (freeE_of_cumulant_easyPlane 0 0 0 0 true one_ne_zero (q := fun a b => press (Real.cos (π * a)) b z)
      (fun p s _ _ _ b => press_lim (Real.cos (π * (p / s))) b z) hq H h0 h1 b)

end XXZ.AnnalsGibbs.TBA.Chain

#print axioms XXZ.AnnalsGibbs.TBA.Chain.press_of_cumulant_isotropic
#print axioms XXZ.AnnalsGibbs.TBA.Chain.press_of_cumulant_easyAxis
#print axioms XXZ.AnnalsGibbs.TBA.Chain.press_of_chain_isotropic
#print axioms XXZ.AnnalsGibbs.TBA.Chain.press_of_chain_easyAxis
#print axioms XXZ.AnnalsGibbs.TBA.Chain.press_of_cumulant_rational
#print axioms XXZ.AnnalsGibbs.TBA.Chain.press_of_cumulant_easyPlane

end
