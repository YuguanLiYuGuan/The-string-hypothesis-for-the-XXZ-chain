import Bridge.Uncond
import Bridge.PairLimit
import Bridge.RespLimit
import Bridge.ExtraResp
import Bridge.AngleCont
import Bridge.Premises

/-!
(P3) for the finite chain at every angle 0 < α ≤ 1/2, without a premise.

Im d_{D_k}(x + iφ_{D_k}; b, z) = π f_{D_k}(x) for every row k of the table, x ≠ 0 and all real b, z (08_easyplane.tex:317-325,
464-466).  At rational angles it follows from the second line of (3.19): the column with one extra pair has a simple leading
eigenvalue (`PairCol.extraSimple`), its mixed derivatives are the b-derivatives of d_D at b = 0 (`extraResponse`), its fused
eigenvalues satisfy (3.20)-(3.23) and (4.29) (`Plane.FusionP` in `Plane.RespPlane`), and both sides are analytic in b.  The
irrational angles follow by continuity in the angle.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX.QtmClose (Angle)
open Product
open Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)

/-- **The second line of (3.19)**, ∂_{β_1}⋯∂_{β_n}∂_λ log Λ = ∂_b^n d_D(u; b, z) at zero, for D = M + 2. -/
theorem extraResponse {M : ℕ} (a : Angle) {phaseBit : Bool} (z : ℝ) {u : ℂ} (hu : u.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit a.t (u.im - MetricForm.Line.phase phaseBit)) : ExtraResponse M a z u :=
  extraResponse_zero hu ha fun hi n A => PairCol.extra_trace a z hu ha hi n A

/-- **The Taylor coefficients of b ↦ d_{D_k}(x₀ + iφ_{D_k}; b, z) at a rational angle** are those of the column with one extra
pair. -/
theorem respPlane {α z x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) {k : ℕ} (hk : 1 ≤ k)
    (hk2 : (k:ℕ∞) ≤ Plane.len α) (hx : x₀ ≠ 0) :
    Plane.RespPlane α z k x₀ fun b => dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀ := by
  obtain ⟨a, ha⟩ := ExtraPair.exists_angle h0 h1 hq
  obtain ⟨M, hM, -, -⟩ := row_conditions h0 h1 hk hk2
  have hA := (Plane.isLen_len h0 h1).adm hk hk2
  obtain ⟨j, hj⟩ := phase_parity α k
  have hb : Plane.phD α k = MetricForm.Line.phase (parityD α k) + 2 * π * j := by rw [(Inv.centre_eq α k).1, hj]; ring
  have h2 := admissible_row hA hk le_rfl (M := M) hM.symm hb (y := 0)
    (by rw [abs_zero]; have := (hA.inv k le_rfl).c_pos; positivity)
  have hu : ((x₀:ℂ) + (MetricForm.Line.phase (parityD α k) : ℂ) * Complex.I).re ≠ 0 := by simpa using hx
  have h3 : PassNorm.Admissible (M+1) (parityD α k) a.t
      (((x₀:ℂ) + (MetricForm.Line.phase (parityD α k) : ℂ) * Complex.I).im - MetricForm.Line.phase (parityD α k)) := by
    rw [ha]; simpa using h2
  have hS : ExtraSimple (Inv.dimR α k - 1) a z (x₀ + (MetricForm.Line.phase (parityD α k) : ℂ) * Complex.I) := by
    rw [hM]; exact PairCol.extraSimple a z hu h3
  have hR : ExtraResponse (Inv.dimR α k - 2) a z (x₀ + (MetricForm.Line.phase (parityD α k) : ℂ) * Complex.I) := by
    rw [hM]; exact extraResponse a z hu h3
  exact respPlane_clustering h0 h1 hk hk2 hx ha hS hR (temperatures z _)

/-- **(P3) for the finite chain with Δ = cos πα, 0 < α ≤ 1/2, rational or not**: Im d_{D_k}(x₀ + iφ_{D_k}; b, z) = π f_{D_k}(x₀)
for every row k, x₀ ≠ 0, and all real b and z. -/
theorem boundary_value {α b z x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ Plane.len α)
    (hx : x₀ ≠ 0) :
    (dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀).im = π * Plane.fDf α (fun i => (Plane.hole α b z i).fn) k x₀ := by
  by_cases hq : Irrational α
  · exact imag_irrational_of_rational h0 h1 hq hk hx (temperatures z _ b) fun a ha0 ha1 hqa hka => respPlane ha0 ha1 hqa hk hka hx
  · exact imag_rational h0 h1 hq hk hk2 (respPlane h0 h1 hq hk hk2 hx) b

/-- (P3) in the form that is used in the theorems on the finite chain. -/
theorem mid428 {α b z : ℝ} {Λ : ℕ∞} (h0 : 0 < α) (h1 : α ≤ 1/2) (hL : Plane.IsLen α Λ) : Rows.Mid428 α Λ b z :=
  (Rows.mid_iff hL).2 fun _ hr hr2 _ hx => boundary_value h0 h1 hr (hL.eq_len ▸ hr2) hx

#print axioms extraResponse
#print axioms respPlane
#print axioms boundary_value
#print axioms mid428
end XXZ.AnnalsGibbs.TBA.Bridge
end
