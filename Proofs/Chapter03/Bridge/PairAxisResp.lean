import Bridge.ExtraAxisResp
import Bridge.AxisSplitLimit
import Bridge.PairAxisRational

/-!
The second line of (3.19) and the boundary values of d_D for Δ ≥ 1 (05_column.tex:49-87, 07_thermal.tex:111-133).

For every dimension D ≥ 2, all real z and every real x₀, with x₀ ≠ 0 at Δ = 1 and sin(x₀/2) ≠ 0 for Δ > 1, the function
b ↦ d_D(x₀; b, z) is real analytic, and for every n its n-th derivative at b = 0 is ∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero
displacements, where Λ is the leading eigenvalue of the column with one extra pair of dimension D at x₀ and n temperature pairs.
With the fusion data (3.20)-(3.23) of that column this is `Column.RespLine` for `AxPass.dRat` and `Column.RespCirc` for
`AxPass.dSin`: `respLine_dRat`, `respCirc_half`, and `respCirc_dSin` for sin x₀ ≠ 0, the condition of 04_inversion.tex:19-21.

The derivatives at b = 0 of the finite means have two limits as L → ∞, the mixed derivatives of log Λ (`limit_isotropic`,
`limit_easyAxis`) and the derivatives of d_D (`finiteRat_derivative`, `finiteSin_derivative`).

`im_dRat`, `im_dSin`: Im d_D(x₀; b, z) = πf_D(x₀) for all real b and z, for the solutions of (4.2)-(4.4).
-/

set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
open AxPass ExtraAxis
variable {D : ℕ} {x₀ : ℝ}

/-! ### Δ = 1 -/

/-- **The second line of (3.19) at Δ = 1** for d_D(x₀; b, z), for every D ≥ 2, every real x₀ ≠ 0 and all real z. -/
theorem respLine_dRat (hD : 2 ≤ D) (hx : x₀ ≠ 0) (z : ℝ) : Column.RespLine z (D-1) x₀ fun b => dRat b z D x₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k+1 := ⟨D-1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hy : |(x₀:ℂ).im| < 1 := by simp
  exact respLine_pair hk hx (simple_isotropic hk hy hx z) (fun b _ => dRat_analytic hy hx b z hD) fun n A =>
    tendsto_nhds_unique (limit_isotropic hk hy hx z A) (finiteRat_derivative hy hx 0 z hD n)

/-- **Im d_D(x₀; b, z) = πf_D(x₀) at Δ = 1** for all real b and z, D ≥ 2 and x₀ ≠ 0, with
f_D = s * (a_{D-1} - a_{D+1}) - 2 s * H_{D-1} for the solutions l, T of (4.2)-(4.4). -/
theorem im_dRat {z : ℝ} {l T : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b))
    (hT : ∀ b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l b j x)) (T b))
    (hD : 2 ≤ D) (hx : x₀ ≠ 0) (b : ℝ) :
    (dRat b z D x₀).im = π * lineModel.fAx (holes (l b) (T b)) (D-1) x₀ :=
  (respLine_dRat hD hx z).im_eq hl hT (by omega) b

/-! ### Δ > 1 -/

variable {Δ : ℝ}

/-- **The second line of (3.19) for Δ > 1** for d_D(x₀; b, z), for every D ≥ 2, every real x₀ with sin(x₀/2) ≠ 0 and all real z.
The value x₀ = π is included. -/
theorem respCirc_half (hΔ : 1 < Δ) (hD : 2 ≤ D) (hx : Real.sin (x₀/2) ≠ 0) (z : ℝ) :
    Column.RespCirc Δ z (D-1) x₀ fun b => dSin hΔ b z D x₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k+1 := ⟨D-1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hy : |(x₀:ℂ).im| < Real.arcosh Δ := by simpa using Real.arcosh_pos hΔ
  exact respCirc_pair hΔ hk hx (simple_easyAxis hk hy hx z) (fun b _ => dSin_analytic hΔ hy hx b z hD) fun n A =>
    tendsto_nhds_unique (limit_easyAxis hΔ hk hy hx z A) (finiteSin_derivative hΔ hy hx 0 z hD n)

/-- The same for the real x₀ with sin x₀ ≠ 0. -/
theorem respCirc_dSin (hΔ : 1 < Δ) (hD : 2 ≤ D) (hx : Real.sin x₀ ≠ 0) (z : ℝ) :
    Column.RespCirc Δ z (D-1) x₀ fun b => dSin hΔ b z D x₀ :=
  respCirc_half hΔ hD (half_ne hx) z

/-- **Im d_D(x₀; b, z) = πf_D(x₀) for Δ > 1** for all real b and z, D ≥ 2 and sin(x₀/2) ≠ 0, with
f_D = s * (a_{D-1} - a_{D+1}) - 2 s * H_{D-1} on the circle ℝ/2πℤ for the solutions l, T of (4.2)-(4.4). -/
theorem im_dSin (hΔ : 1 < Δ) {z : ℝ} {l T : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b))
    (hT : ∀ b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l b j x)) (T b))
    (hD : 2 ≤ D) (hx : Real.sin (x₀/2) ≠ 0) (b : ℝ) :
    (dSin hΔ b z D x₀).im = π * (circleModel Δ hΔ).fAx (holes (l b) (T b)) (D-1) (x₀ : Circ) :=
  (respCirc_half hΔ hD hx z).im_eq hΔ hl hT (by omega) b

#print axioms respLine_dRat
#print axioms im_dRat
#print axioms respCirc_half
#print axioms respCirc_dSin
#print axioms im_dSin
end XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
end
