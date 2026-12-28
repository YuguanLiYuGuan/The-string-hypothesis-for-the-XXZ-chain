import Bridge.ThmA
import StringsIX.QtmCloseDecay

/-!
The second line of (3.19) for the extra pair of the column, as propositions on the objects of StringsIX.

(P3), Im d_{D_k}(x₀ + iφ_{D_k}) = π f_{D_k}(x₀), follows from the Taylor coefficients at b = 0 of b ↦ d_{D_k} (`Plane.RespPlane`,
`Plane.RespAngle` in `ClaudeTBATayP5`).  These coefficients come from the column with n temperature pairs and one extra pair of
dimension D = m + 1 at u = x₀ + iφ (05_column.tex:27-30).  Two statements on this column are needed:

* `ExtraSimple`: at zero displacement the eigenvalue 2cosh(z/2) on the product of scalar vectors is simple (05_column.tex:37-46);
* `ExtraResponse`: ∂_{β_1}⋯∂_{β_n}∂_λ log Λ = ∂_b^n d_D(u; b, z) at zero, the second line of (3.19).

`imag_rational`, `imag_irrational` derive (P3) for the thermal mean `dMean` in the form used by `chain_rational`,
`chain_irrational`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX
open Distinct.ColumnTrace
open StringsIX.QtmClose (Angle)
open StringsIX.QtmClose.Expansion
open StringsIX.Resonance.Opp.General (dLimit)
open Product.ScalarQuotient (Interior)
open Step61.Site.Fusion.Spin.MetricForm

/-- 05_column.tex:37-46: at zero displacement the leading eigenvalue 2cosh(z/2) of the column with n temperature pairs and one
pair of dimension m + 1 at u is simple, for every n. -/
def ExtraSimple (m : ℕ) (a : Angle) (z : ℝ) (u : ℂ) : Prop := ∀ n : ℕ,
  SimpleAtZero (W (Extra.size n m) a.η z (Extra.center n u)) (distinguished (Extra.size n m)) (tensor (Extra.size n m) a.η)

/-- The second line of (3.19) for D = M + 2: ∂_{β_1}⋯∂_{β_n}∂_λ log Λ = ∂_b^n d_D(u; b, z) at zero, for the normalized
eigenvalue Λ of any analytic continuation of the leading eigenvector. -/
def ExtraResponse (M : ℕ) (a : Angle) (z : ℝ) (u : ℂ) : Prop :=
  ∀ (hi : Interior (M+1) (Line.anisotropy a.t)) (n : ℕ) (A : Extra.Line n (M+1) a z u),
    Jets.mixed (Extra.displacement a.η n) Finset.univ (fun l => Complex.log (A.value l)) 0 =
      iteratedDeriv n (fun b : ℝ => dLimit M hi b z u) 0

/-- (P3) at a rational angle from the Taylor coefficients of the column. -/
theorem imag_rational {α z : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) {k : ℕ} (hk : 1 ≤ k)
    (hk2 : (k:ℕ∞) ≤ Plane.len α) {x₀ : ℝ}
    (H : Plane.RespPlane α z k x₀ fun b => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀) (b : ℝ) :
    (dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀).im = π * Plane.fDf α (fun i => (Plane.hole α b z i).fn) k x₀ := by
  have h := (Plane.RespPlane.response h0 h1 hq hk hk2 H b).2
  rw [div_eq_iff Real.pi_ne_zero] at h
  rw [h, mul_comm]

/-- (P3) at an irrational angle from the Taylor coefficients at the rational angles and the continuity of d_{D_k} in the angle. -/
theorem imag_irrational {α b z : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ}
    (H : Plane.RespAngle α b z k x₀ fun a b => dMean (Inv.dimR a k - 2) (π*a) (parityD a k) b z x₀) :
    (dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀).im = π * Plane.fDf α (fun i => (Plane.hole α b z i).fn) k x₀ := by
  have h := (Plane.RespAngle.response h0 h1 hi hk H).2
  rw [div_eq_iff Real.pi_ne_zero] at h
  rw [h, mul_comm]

#print axioms imag_rational
#print axioms imag_irrational
end XXZ.AnnalsGibbs.TBA.Bridge
end
