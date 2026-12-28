import Bridge.StepsBase
import AnnalsGibbs.ClaudeTBASplitC5
import AnnalsGibbs.ClaudeTBAGapC16
import AnnalsGibbs.ClaudeTBAGapC30

/-!
(6.1), the phase and the modulus of Ψ_U for the finite chains with Δ = cos πα, 0 < α ≤ 1/2 (13b_precision.tex:17-78).

Ψ_U is formed with the fused eigenvalues F_ij of the joint eigenvector i of the sector N = m_L: `Har.PsiO` for a row j with a
successor in the table, and `Har.PsiT`, `Har.PsiV` for the two types of the terminal pair at α = p/s.  The real line of the paper
is the line Im w = -s with s = `Har.hgtO α j` and s = `Har.hgtT α J`.  The probability is the Gibbs law e^{-bE} on the
eigenvectors of the sector, m_L/L → ν, 0 < ν < 1, p_z(b,z) = ν - 1/2, and [x₁,x₂] is a compact interval without the point 0.

* `eq61_ordinary`, `eq61_terminal`: (6.1).
* `phase_ordinary`, `phase_terminal`: the limit of p_U' = σΨ_U'/(2πi rLΨ_U) in a complex neighbourhood of [x₁,x₂] and its bounds.
* `norm_ordinary`, `norm_terminal`: |Ψ_U| = 1 + O(e^{-γL}) on [x₁,x₂].
There is no premise on the chain.  The statements for Δ ≥ 1 are in `StepsPhaseAxis.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Har (PsiO PsiT PsiV PhaseLim PhaseBd rowO rowT hgtO hgtT)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν α x₁ x₂ : ℝ} [∀ L, Nonempty (Sector L (m L))]
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
  (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)

set_option quotPrecheck false
local notation "𝐅[" L ", " i "]" => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)
local notation "𝐡[" L "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L
local notation "𝐍[" L "]" => (((ends per a g).r * L : ℕ) : ℝ)

/-! ### Rows with a successor -/

section Ordinary
variable (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : ((j+1:ℕ):ℕ∞) ≤ len α)
include hF h0 h1 hm hν hν' hn hz hj hj2 hx

/-- **(6.1) for a row j with a successor**: 𝔇Ψ_U = (πrL)⁻¹∂_y log|Ψ_U| tends in probability, uniformly on [x₁,x₂], to
-2σS_A + X_u + X_{D+v} - 2C_dX_v, and this function is -2σT_j. -/
theorem eq61_ordinary :
    (∀ x, rowO α (hE (len α) α b z) j x = -(2 * (row α j).σ * TE α b z j x)) ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => gibbs per (π*α) a g V b L {i | ∃ x ∈ Icc x₁ x₂,
        ε ≤ |Har.DD 𝐍[L] (PsiO 𝐡[L] 𝐅[L, i] (row α j).u (row α j).v) ((x : ℂ) - hgtO α j * Complex.I) -
          rowO α (hE (len α) α b z) j x|}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  exact DPsi_ordinary_of_est _ (isLen_len h0 h1) b z _ (ends_unit per a g) r (conj_plane hF hr) (num hn _ _) (hol_plane hF hr)
    (fun _ h2 h3 => sec_plane hF h0 h1 hm hν hν' hn hz h2 h3) hj hj2 hx

/-- **The derivative of the phase of a row j with a successor** (13b_precision.tex:60-78), p_U' = σ_jΨ_U'/(2πi rLΨ_U).  On an open
rectangle about [x₁,x₂] - is it converges in probability, uniformly on compact subsets, to a holomorphic function equal to T_j on
the line Im w = -s; and on a closed rectangle about [x₁,x₂] - is, with probability tending to one, Re p_U' ≥ c₁ > 0 and
|p_U'| ≤ C. -/
theorem phase_ordinary (h12 : x₁ ≤ x₂) :
    let Ψ := fun L i => PsiO 𝐡[L] 𝐅[L, i] (row α j).u (row α j).v
    (∃ τ : ℝ, 0 < τ ∧
      PhaseLim (gibbs per (π*α) a g V b) (row α j).σ (fun L => 𝐍[L]) Ψ (TE α b z j) x₁ x₂ (hgtO α j) τ) ∧
      PhaseBd (gibbs per (π*α) a g V b) (row α j).σ (fun L => 𝐍[L]) Ψ x₁ x₂ (hgtO α j) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  exact Har.phase_ordinary_of_est _ (isLen_len h0 h1) b z _ (ends_unit per a g) r (conj_plane hF hr) (num hn _ _)
    (hol_plane hF hr) (fun _ h2 h3 => sec_plane hF h0 h1 hm hν hν' hn hz h2 h3) hj hj2 h12 hx

omit hz in
/-- **|Ψ_U| = 1 + O(e^{-γL}) on the real interval** (13b_precision.tex:45-58) for a row j with a successor. -/
theorem norm_ordinary (h12 : x₁ ≤ x₂) :
    ∃ C γ : ℝ, 0 < γ ∧ Tendsto (fun L => gibbs per (π*α) a g V b L {i | ¬ ∀ x ∈ Icc x₁ x₂,
      |‖PsiO 𝐡[L] 𝐅[L, i] (row α j).u (row α j).v ((x:ℂ) - hgtO α j * Complex.I)‖ - 1| ≤ C * Real.exp (-(γ * L))})
        atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  exact Inv.norm_ordinary (ends per a g) (conj_plane hF hr) (hol_plane hF hr) (ends_unit per a g) (isLen_len h0 h1)
    (fun _ h2 h3 => rate_plane hF h0 h1 hm (Gibbs.Bond.interior_of_limit hν hν' hn) h2 h3) hj hj2 h12 hx
end Ordinary

/-! ### The terminal pair at α = p/s -/

section Terminal
variable {J : ℕ} (hJ : Complete α J) {p : ℤ} (hp : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p)

local notation "ω[" L "]" => ((-1 : ℂ)^((ends per a g).r * m L))^p

theorem omega_norm (n : ℕ) (p : ℤ) : ‖((-1 : ℂ)^n)^p‖ = 1 := by rw [norm_zpow, norm_pow, norm_neg, norm_one, one_pow, one_zpow]

include hF hJ hm hν hν' hn hz hx

/-- **(6.1) for the terminal pair**, α = p/s, ω_* = (-1)^{prN}: 𝔇Ψ_U of Ψ_U = ω_*F_{0u}/F_{us} tends in probability, uniformly on
[x₁,x₂], to -2σS_c + X_u - X_v, and this function is -2σT_J. -/
theorem eq61_terminal :
    (∀ x, rowT α (hE J α b z) J x = -(2 * (row α J).σ * TE α b z J x)) ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => gibbs per (π*α) a g V b L {i | ∃ x ∈ Icc x₁ x₂,
        ε ≤ |Har.DD 𝐍[L] (PsiT ω[L] 𝐅[L, i] (row α J).u (row α J).v) ((x : ℂ) - hgtT α J * Complex.I) -
          rowT α (hE J α b z) J x|}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  have hL := hJ.isLen
  exact DPsi_terminal_of_est _ hL b z _ (ends_unit per a g) r (conj_plane hF hr) (num hn _ _) (hol_plane hF hr)
    (fun _ h2 h3 => sec_plane hF hL.pos hL.le_half hm hν hν' hn hz h2 (h3.trans hL.eq_len.le)) rfl
    (ς := fun L _ => ω[L]) (fun L _ => omega_norm _ p) hx

include hp

/-- **The derivatives of the phases of the two terminal types** (13b_precision.tex:37-43, 60-78), p_U' = σ_JΨ_U'/(2πi rLΨ_U) and
p_V' = -σ_JΨ_V'/(2πi rLΨ_V), both with the limit T_J: the statements of `phase_ordinary`. -/
theorem phase_terminal (h12 : x₁ ≤ x₂) :
    let n := fun L => Har.mult (ends per a g) ((π*α : ℝ) * Complex.I) L p ((row α J).u + (row α J).v)
    let ΨU := fun L i => PsiT ω[L] 𝐅[L, i] (row α J).u (row α J).v
    let ΨV := fun L i => PsiV ω[L] (n L) 𝐅[L, i] (row α J).u (row α J).v
    (∃ τ : ℝ, 0 < τ ∧
      PhaseLim (gibbs per (π*α) a g V b) (row α J).σ (fun L => 𝐍[L]) ΨU (TE α b z J) x₁ x₂ (hgtT α J) τ ∧
      PhaseLim (gibbs per (π*α) a g V b) (-(row α J).σ) (fun L => 𝐍[L]) ΨV (TE α b z J) x₁ x₂ (hgtT α J) τ) ∧
      PhaseBd (gibbs per (π*α) a g V b) (row α J).σ (fun L => 𝐍[L]) ΨU x₁ x₂ (hgtT α J) ∧
      PhaseBd (gibbs per (π*α) a g V b) (-(row α J).σ) (fun L => 𝐍[L]) ΨV x₁ x₂ (hgtT α J) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  have hL := hJ.isLen
  exact Har.phase_terminal_of_est _ hL b z _ (ends_unit per a g) r (conj_plane hF hr) (num hn _ _) (hol_plane hF hr)
    (fun _ h2 h3 => sec_plane hF hL.pos hL.le_half hm hν hν' hn hz h2 (h3.trans hL.eq_len.le)) rfl hp
    (ς := fun L _ => ω[L]) (fun L _ => omega_norm _ p) h12 hx

omit hz in
/-- **|Ψ_U| and |Ψ_V| are 1 + O(e^{-γL}) on the real interval** (13b_precision.tex:45-58) for the terminal pair. -/
theorem norm_terminal :
    ∃ C γ : ℝ, 0 < γ ∧ Tendsto (fun L => gibbs per (π*α) a g V b L {i | ¬ ∀ x ∈ Icc x₁ x₂,
      |‖PsiT ω[L] 𝐅[L, i] (row α J).u (row α J).v ((x:ℂ) - hgtT α J * Complex.I)‖ - 1| ≤ C * Real.exp (-(γ * L)) ∧
      |‖PsiV ω[L] (Har.mult (ends per a g) ((π*α : ℝ) * Complex.I) L p ((row α J).u + (row α J).v)) 𝐅[L, i] (row α J).u
        (row α J).v ((x:ℂ) - hgtT α J * Complex.I)‖ - 1| ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  have hL := hJ.isLen
  exact Inv.norm_terminal (ends per a g) (conj_plane hF hr) (hol_plane hF hr) (ends_unit per a g) hJ
    (fun _ h2 h3 => rate_plane hF hL.pos hL.le_half hm (Gibbs.Bond.interior_of_limit hν hν' hn) h2 (h3.trans hL.eq_len.le))
    (ς := fun L _ => ω[L]) (fun L _ => Har.omega_sq _ p) hp hx
end Terminal

#print axioms eq61_ordinary
#print axioms phase_ordinary
#print axioms norm_ordinary
#print axioms eq61_terminal
#print axioms phase_terminal
#print axioms norm_terminal
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
