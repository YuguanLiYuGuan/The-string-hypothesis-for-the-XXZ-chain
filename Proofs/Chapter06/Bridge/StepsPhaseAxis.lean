import Bridge.StepsBase
import AnnalsGibbs.ClaudeTBASplitC5
import AnnalsGibbs.ClaudeTBAGapC17
import AnnalsGibbs.ClaudeTBAGapC30

/-!
(6.1), the phase and the modulus of Ψ_U for the finite chains with Δ ≥ 1 (13b_precision.tex:17-78), in the notation of
`StepsPhase.lean`: Ψ = `Har.PsiO` with u = k = j+1, v = 1, on the line Im w = -(k+2)t, for every row k ≥ 1 (Δ = 1, t = 1;
Δ > 1, t = arcosh Δ).  The interval [x₁,x₂] does not contain 0 for Δ = 1; for Δ > 1 it lies in (0,2π) and does not contain π.
l, T are the solutions of (4.2)-(4.4).

* `eq61_isotropic`, `eq61_easyAxis`: (6.1).
* `phase_isotropic`, `phase_easyAxis`: the limit of Ψ'/(2πi rLΨ) in a complex neighbourhood of [x₁,x₂] and its bounds.
* `norm_isotropic`, `norm_easyAxis`: |Ψ| = 1 + O(e^{-γL}) on [x₁,x₂].
There is no premise on the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Har (PsiO PhaseLim PhaseBd)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν x₁ x₂ : ℝ} [∀ L, Nonempty (Sector L (m L))] (j : ℕ)

set_option quotPrecheck false
local notation "𝐍[" L "]" => (((ends per a g).r * L : ℕ) : ℝ)

/-! ### Δ = 1 -/

section Isotropic
variable (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L) {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
  (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)

local notation "𝚿[" L ", " i "]" => PsiO ((ends per a g).h id (fun _ => 1) Complex.I L)
  (fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) (j+1) 1

include hF hm hl hT hν hν' hn hz hx

/-- **(6.1) at Δ = 1**, row k = j+1: 𝔇Ψ = (πrL)⁻¹∂_y log|Ψ| tends in probability, uniformly on [x₁,x₂], to
-2a_k + X_k + X_{k+2}, and this function is -2T_k. -/
theorem eq61_isotropic :
    (∀ x, -2 * lineModel.a (j+1) x + lineModel.XAx (holes (l z b) (T z b)) (j+1) x +
      lineModel.XAx (holes (l z b) (T z b)) (j+3) x = -2 * T z b (j+1) x) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => gibbsD 1 per a g V b L {i | ∃ x ∈ Icc x₁ x₂,
      ε ≤ |Har.DD 𝐍[L] 𝚿[L, i] ((x : ℂ) - ((j+3:ℕ)*1 : ℝ) * Complex.I) -
        (-2 * lineModel.a (j+1) x + lineModel.XAx (holes (l z b) (T z b)) (j+1) x +
          lineModel.XAx (holes (l z b) (T z b)) (j+3) x)|}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_isotropic hF
  exact DPsi_isotropic_of_est _ (hl z b) (hT z b) _ (ends_unit per a g) r (conj_isotropic hF hr) (num hn _ _)
    (hol_isotropic hF hr) (fun _ hD => sec_isotropic hF hm hl hT hν hν' hn hz hD) j hx

/-- **The derivative of the phase at Δ = 1** (13b_precision.tex:60-78), p' = Ψ'/(2πi rLΨ), row k = j+1: it converges in
probability, uniformly on compact subsets of an open rectangle about [x₁,x₂] - i(k+2), to a holomorphic function equal to T_k on
the real line, and on a closed rectangle, with probability tending to one, Re p' ≥ c₁ > 0 and |p'| ≤ C. -/
theorem phase_isotropic (h12 : x₁ ≤ x₂) :
    let Ψ := fun L i => 𝚿[L, i]
    (∃ τ : ℝ, 0 < τ ∧ PhaseLim (gibbsD 1 per a g V b) 1 (fun L => 𝐍[L]) Ψ (T z b (j+1)) x₁ x₂ ((j+3:ℕ)*1) τ) ∧
      PhaseBd (gibbsD 1 per a g V b) 1 (fun L => 𝐍[L]) Ψ x₁ x₂ ((j+3:ℕ)*1) := by
  obtain ⟨r, hr⟩ := exists_roots_isotropic hF
  exact Har.phase_isotropic_of_est _ (hl z b) (hT z b) _ (ends_unit per a g) r (conj_isotropic hF hr) (num hn _ _)
    (hol_isotropic hF hr) (fun _ hD => sec_isotropic hF hm hl hT hν hν' hn hz hD) j h12 hx

omit hl hT hz in
/-- **|Ψ| = 1 + O(e^{-γL}) on the real interval** (13b_precision.tex:45-58) at Δ = 1, row k = j+1. -/
theorem norm_isotropic :
    ∃ C γ : ℝ, 0 < γ ∧ Tendsto (fun L => gibbsD 1 per a g V b L {i | ¬ ∀ x ∈ Icc x₁ x₂,
      |‖𝚿[L, i] ((x:ℂ) - ((j+3:ℕ)*1 : ℝ) * Complex.I)‖ - 1| ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_isotropic hF
  have e1 : ((1:ℝ):ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have H := Inv.norm_axis (P := gibbsD 1 per a g V b) (F := fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i))
    (Q := fun L i => Qline (r L i)) (x₁ := x₁) (x₂ := x₂) differentiable_id (differentiable_const (1:ℂ)) (ends per a g)
    (ends_unit per a g) one_pos (fun L i => Inv.geo_line (conj_isotropic hF hr L i))
    (by rw [e1]; exact hol_isotropic hF hr)
    (by rw [e1]; exact fun D hD => rate_isotropic hF hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD) (by simp)
    isClosed_singleton (Nat.succ_pos j) hx
  have e2 : (((j+1:ℕ):ℝ)+2) * 1 = (j+3:ℕ)*1 := by push_cast; ring
  simp only [e1, e2] at H
  exact H
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L)) (hΔ : 1 < Δ) (hm : ∀ L, m L ≤ L)
  {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
  (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π)

local notation "𝚿[" L ", " i "]" => PsiO ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
  (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) (j+1) 1

include hF hΔ hm hl hT hν hν' hn hz hx

/-- **(6.1) for Δ > 1**, row k = j+1: the statement of `eq61_isotropic` on ℝ/2πℤ. -/
theorem eq61_easyAxis :
    (∀ x : ℝ, -2 * (circleModel Δ hΔ).a (j+1) (x : Circ) + (circleModel Δ hΔ).XAx (holes (l z b) (T z b)) (j+1) (x : Circ) +
      (circleModel Δ hΔ).XAx (holes (l z b) (T z b)) (j+3) (x : Circ) = -2 * T z b (j+1) (x : Circ)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => gibbsD Δ per a g V b L {i | ∃ x ∈ Icc x₁ x₂,
      ε ≤ |Har.DD 𝐍[L] 𝚿[L, i] ((x : ℂ) - ((j+3:ℕ)*Real.arcosh Δ : ℝ) * Complex.I) -
        (-2 * (circleModel Δ hΔ).a (j+1) (x : Circ) + (circleModel Δ hΔ).XAx (holes (l z b) (T z b)) (j+1) (x : Circ) +
          (circleModel Δ hΔ).XAx (holes (l z b) (T z b)) (j+3) (x : Circ))|}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_easyAxis hF
  exact DPsi_easyAxis_of_est _ hΔ (hl z b) (hT z b) _ (ends_unit per a g) r (conj_easyAxis hF hr) (num hn _ _)
    (hol_easyAxis hF hr) (fun _ hD => sec_easyAxis hF hΔ hm hl hT hν hν' hn hz hD) j hx

/-- **The derivative of the phase for Δ > 1** (13b_precision.tex:60-78): the statement of `phase_isotropic` on ℝ/2πℤ. -/
theorem phase_easyAxis (h12 : x₁ ≤ x₂) :
    let Ψ := fun L i => 𝚿[L, i]
    (∃ τ : ℝ, 0 < τ ∧ PhaseLim (gibbsD Δ per a g V b) 1 (fun L => 𝐍[L]) Ψ (fun x => T z b (j+1) (x : Circ)) x₁ x₂
      ((j+3:ℕ)*Real.arcosh Δ) τ) ∧
      PhaseBd (gibbsD Δ per a g V b) 1 (fun L => 𝐍[L]) Ψ x₁ x₂ ((j+3:ℕ)*Real.arcosh Δ) := by
  obtain ⟨r, hr⟩ := exists_roots_easyAxis hF
  exact Har.phase_easyAxis_of_est _ hΔ (hl z b) (hT z b) _ (ends_unit per a g) r (conj_easyAxis hF hr) (num hn _ _)
    (hol_easyAxis hF hr) (fun _ hD => sec_easyAxis hF hΔ hm hl hT hν hν' hn hz hD) j h12 hx

omit hl hT hz in
/-- **|Ψ| = 1 + O(e^{-γL}) on the real interval** (13b_precision.tex:45-58) for Δ > 1, row k = j+1. -/
theorem norm_easyAxis :
    ∃ C γ : ℝ, 0 < γ ∧ Tendsto (fun L => gibbsD Δ per a g V b L {i | ¬ ∀ x ∈ Icc x₁ x₂,
      |‖𝚿[L, i] ((x:ℂ) - ((j+3:ℕ)*Real.arcosh Δ : ℝ) * Complex.I)‖ - 1| ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_easyAxis hF
  have H := Inv.norm_axis (P := gibbsD Δ per a g V b)
    (F := fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) (Q := fun L i => Qcirc (r L i))
    (x₁ := x₁) (x₂ := x₂) Complex.differentiable_sin Complex.differentiable_cos (ends per a g) (ends_unit per a g)
    (Real.arcosh_pos hΔ) (fun L i => Inv.geo_circ _ (conj_easyAxis hF hr L i)) (hol_easyAxis hF hr)
    (fun D hD => rate_easyAxis hF hΔ hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD) (Har.sin_eta _)
    (isClosed_eq Real.continuous_sin continuous_const) (Nat.succ_pos j)
    fun x hx' => Har.sin_ne (hx x hx').1 (hx x hx').2.1 (hx x hx').2.2
  have e2 : (((j+1:ℕ):ℝ)+2) * Real.arcosh Δ = (j+3:ℕ)*Real.arcosh Δ := by push_cast; ring
  simp only [e2] at H
  exact H
end EasyAxis

#print axioms eq61_isotropic
#print axioms phase_isotropic
#print axioms norm_isotropic
#print axioms eq61_easyAxis
#print axioms phase_easyAxis
#print axioms norm_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
