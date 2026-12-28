import AnnalsGibbs.ClaudeTBAGapA8
import AnnalsGibbs.ClaudeTBATayC
import AnnalsGibbs.ClaudeTBATayR2

/-!
The pressure and the response kernels for Δ ≥ 1 from the relations of the finite chain (07_thermal.tex:4-133).

`ChainData` contains (3.20)-(3.23), holomorphy of the transfer eigenvalues in the displacements and the upper bound
|𝒯_D(x; λ)| ≤ χ_D (C' U_D)^n of 07_thermal.tex:26.  The common neighbourhood, the elimination (4.12) and the comparison of the
Taylor coefficients at b = 0 then give, with (3.19) and the real analyticity in b, p = P and Im d_{k+1}/π = f_{k+1} for every
real b.  The bound of the ratios 𝒯̃_D(x; λ)/𝒯̃_D(x; 0) is not a hypothesis here.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA
namespace Column
open Raw Taylor

section Pressure
variable {z : ℝ} {ρ : ℕ → ℝ} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ} {p : ℝ → ℝ}

/-- **p = P for every real b, Δ = 1, from the relations of the finite chain** (07_thermal.tex:4-109).  For every n ≥ 1 let the
fused transfer eigenvalues of n temperature pairs at the field z satisfy (3.20)-(3.23) and the bound of 07_thermal.tex:26 for
small displacements, and let the first line of (3.19) hold: ∂_{β_1} ⋯ ∂_{β_n} log Λ at β = 0 is the n-th derivative of p(b) + b at
b = 0.  If p is real analytic with p(0) = log(2 cosh(z/2)), then p(b) is the function P(b) of (4.8) for every real b. -/
theorem pressure_of_chain_isotropic
    (H : ∀ n, 1 ≤ n → ChainData phiR 1 z (fun _ => 1) (fun _ => 0) (fun D y => D + |y.re|) (ρ n) (T n) (Tr n))
    (hp : AnalyticOnNhd ℝ p univ) (h0 : p 0 = Real.log (2 * Real.cosh (z/2)))
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => p b + b) 0 : ℝ)) {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (b : ℝ) :
    p b = pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b) := by
  have h1 : ∀ n, 1 ≤ n → ∃ U : Set (Fin n → ℂ), FusionData phiR 1 z (fun _ => 1) (fun _ => 0) U (T n) (Tr n) ∧
      ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) U := fun n hn => by
    obtain ⟨U, -, h⟩ := fusionData_isotropic one_pos (H n hn)
    exact ⟨U, h⟩
  choose! U hU using h1
  exact pressure_isotropic (fun n hn => (hU n hn).1) (fun n hn => (hU n hn).2) hp h0 hC hl b

/-- **p = P for every real b, Δ > 1, from the relations of the finite chain**, with t = arcosh Δ, g = sinh t and eigenvalues of
period 2π in the spectral variable.  The first line of (3.19) is that of p(b) + bΔ. -/
theorem pressure_of_chain_easyAxis {Δ : ℝ} (hΔ : 1 < Δ)
    (H : ∀ n, 1 ≤ n → ChainData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0)
      (fun D _ => Real.exp (D * Real.arcosh Δ / 2)) (ρ n) (T n) (Tr n))
    (hT : ∀ n, 1 ≤ n → ∀ lam ∈ ball (0 : Fin n → ℂ) (ρ n), ∀ D, 1 ≤ D → ∀ y, T n D lam (y + 2 * π) = T n D lam y)
    (hp : AnalyticOnNhd ℝ p univ) (h0 : p 0 = Real.log (2 * Real.cosh (z/2)))
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0) (Tr n)
          fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) = (iteratedDeriv n (fun b => p b + b * Δ) 0 : ℝ))
    {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (b : ℝ) :
    p b = pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b
      (l b) := by
  have h1 : ∀ n, 1 ≤ n → ∃ U : Set (Fin n → ℂ), U ⊆ ball 0 (ρ n) ∧
      FusionData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0) U (T n) (Tr n) ∧
      ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr n D lam y) U := fun n hn => by
    obtain ⟨U, hs, h⟩ := fusionData_easyAxis (Real.arcosh_pos hΔ) (H n hn) (hT n hn)
    exact ⟨U, hs, h⟩
  choose! U hU using h1
  exact pressure_easyAxis hΔ (fun n hn => (hU n hn).2.1) (fun n hn lam hl => hT n hn lam ((hU n hn).1 hl))
    (fun n hn => (hU n hn).2.2) hp h0 hC hl b

end Pressure

section Response
variable {z : ℝ} {ρ : ℕ → ℝ} {T : ℝ → ℕ → ℝ → ℝ} {TD Tr : ∀ n, ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ} {d : ℝ → ℂ}

/-- **The kernels f_{k+1}, Δ = 1, from the relations of the finite chain** (07_thermal.tex:111-133).  For every n ≥ 0 let the
fused transfer eigenvalues of one pair of dimension k + 1 and centre x₀ and of n temperature pairs satisfy (3.20)-(3.23) and the
bound of 07_thermal.tex:26, and let the second line of (3.19) hold for a real analytic function d(b) = d_{k+1}(x₀; b, z).  Then
Im d(b)/π = f_{k+1}(x₀) = (s * (a_k - a_{k+2}) - 2 s * H_k)(x₀) for every real b, and d(b) is purely imaginary. -/
theorem response_of_chain_isotropic {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    {k : ℕ} (hk : 1 ≤ k) (x₀ : ℝ)
    (H : ∀ n, ChainData phiR 1 z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (fun D y => D + |y.re|) (ρ n) (TD n) (Tr n))
    (hd : AnalyticOnNhd ℝ d univ)
    (hC : ∀ n, mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamV phiR Complex.I (Fin.cons k fun _ => 1)
      (Fin.cons x₀ fun _ => 0) (Tr n) (disp 1 w))) = iteratedDeriv n d 0) (b : ℝ) :
    d b = ((π * Model.fTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) (l b) (T b) k x₀ : ℝ) : ℂ) * Complex.I ∧
      (d b).im / π = Model.fTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) (l b) (T b) k x₀ := by
  choose U hs hF hA using fun n => fusionData_isotropic one_pos (H n)
  exact response_isotropic hl hT hk x₀ hF hA hd hC b

/-- **The kernels f_{k+1}, Δ > 1, from the relations of the finite chain**, with t = arcosh Δ, g = sinh t and eigenvalues of
period 2π in the spectral variable. -/
theorem response_of_chain_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b)) {k : ℕ} (hk : 1 ≤ k) (x₀ : ℝ)
    (H : ∀ n, ChainData phiT (Real.arcosh Δ) z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0)
      (fun D _ => Real.exp (D * Real.arcosh Δ / 2)) (ρ n) (TD n) (Tr n))
    (hp : ∀ n, ∀ lam ∈ ball (0 : Fin (n+1) → ℂ) (ρ n), ∀ D, 1 ≤ D → ∀ y, TD n D lam (y + 2 * π) = TD n D lam y)
    (hd : AnalyticOnNhd ℝ d univ)
    (hC : ∀ n, mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I)
      (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (Tr n) (disp (Real.sinh (Real.arcosh Δ)) w))) = iteratedDeriv n d 0)
    (b : ℝ) :
    d b = ((π * Model.fTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (l b) (T b) k
        (x₀ : Circ) : ℝ) : ℂ) * Complex.I ∧
      (d b).im / π =
        Model.fTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (l b) (T b) k (x₀ : Circ) := by
  choose U hs hF hA using fun n => fusionData_easyAxis (Real.arcosh_pos hΔ) (H n) (hp n)
  exact response_easyAxis hΔ hl hT hk x₀ hF (fun n lam hl => hp n lam (hs n hl)) hA hd hC b

end Response
end Column

namespace Chain
open Raw Column Taylor
variable {J : ℝ} (h hL hR φ : ℝ) (per : Bool) {z : ℝ} {ρ : ℕ → ℝ} {T Tr : ∀ n, ℕ → (Fin n → ℂ) → ℂ → ℂ} {p : ℝ → ℝ}

/-- **The free energy per site, Δ = 1, from the relations of the finite chain** (07_thermal.tex:107-109).  Let L⁻¹ log Z_L
converge to p(b), real analytic in b, and let the eigenvalues of n temperature pairs, n ≥ 1, satisfy (3.20)-(3.23), the bound of
07_thermal.tex:26 and the first line of (3.19).  Then L⁻¹ log Z_L converges to the function P(b) of (4.8) for every real b. -/
theorem freeE_of_chain_isotropic
    (H : ∀ n, 1 ≤ n → ChainData phiR 1 z (fun _ => 1) (fun _ => 0) (fun D y => D + |y.re|) (ρ n) (T n) (Tr n))
    (hlim : ∀ b, Tendsto (freeE J h hL hR φ per 1 b z) atTop (𝓝 (p b))) (hp : AnalyticOnNhd ℝ p univ)
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) (Tr n) fun i => 2 * Complex.I * β i)) =
      (iteratedDeriv n (fun b => p b + b) 0 : ℝ)) {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (b : ℝ) :
    Tendsto (freeE J h hL hR φ per 1 b z) atTop (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b))) := by
  rw [← pressure_of_chain_isotropic H hp (limit_zero h hL hR φ per hlim) hC hl b]; exact hlim b

/-- **The free energy per site, Δ > 1, from the relations of the finite chain**, with t = arcosh Δ, g = sinh t and eigenvalues of
period 2π in the spectral variable. -/
theorem freeE_of_chain_easyAxis {Δ : ℝ} (hΔ : 1 < Δ)
    (H : ∀ n, 1 ≤ n → ChainData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0)
      (fun D _ => Real.exp (D * Real.arcosh Δ / 2)) (ρ n) (T n) (Tr n))
    (hT : ∀ n, 1 ≤ n → ∀ lam ∈ ball (0 : Fin n → ℂ) (ρ n), ∀ D, 1 ≤ D → ∀ y, T n D lam (y + 2 * π) = T n D lam y)
    (hlim : ∀ b, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (p b))) (hp : AnalyticOnNhd ℝ p univ)
    (hC : ∀ n, 1 ≤ n → mixed n (fun β : Fin n → ℂ => Complex.log
        (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0) (Tr n)
          fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) = (iteratedDeriv n (fun b => p b + b * Δ) 0 : ℝ))
    {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (b : ℝ) :
    Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l b))) := by
  rw [← pressure_of_chain_easyAxis hΔ H hT hp (limit_zero h hL hR φ per hlim) hC hl b]; exact hlim b

end Chain

#print axioms Column.pressure_of_chain_isotropic
#print axioms Column.pressure_of_chain_easyAxis
#print axioms Column.response_of_chain_isotropic
#print axioms Column.response_of_chain_easyAxis
#print axioms Chain.freeE_of_chain_isotropic
#print axioms Chain.freeE_of_chain_easyAxis

end XXZ.AnnalsGibbs.TBA
end
