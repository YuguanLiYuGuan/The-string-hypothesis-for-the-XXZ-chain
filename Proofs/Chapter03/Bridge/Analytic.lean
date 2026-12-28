import StringsIX.MuIXSum
import StringsIX.OppIXTempPath
import AnnalsGibbs.ClaudeTBAEdges

/-!
Real analyticity in b of the thermal mean d_D(ζ; b, z), |Δ| < 1.

`Opp.General.dLimit M hi b z v` (`StringsIX.OppStrictConvergence`) is d_D(ζ; b, z) for D = M + 2 at v = ζ, the sum of the means of
the local terms of the operator A_l of Section 3.1.  Its local terms satisfy the bounds of `TraceLimit.analytic_local`
(`StringsIX.MuIXSum`), so b ↦ d_D(ζ; b, z) is real analytic on ℝ for every fixed ζ in the strip with Re ζ ≠ 0, under the two
finite-volume estimates `BergamaschiChen` of the preprint arXiv:2510.08533v2 (`dLimit_analytic`).  For the dimensions D_j and the
phases φ_{D_j} of the table (4.17) the strip is |Im ζ - φ_{D_j}| < πc_j (`admissible_row`), and this is the field `analytic` of
`Plane.RespPlane` for d_{D_j} (`dRow_analytic`).
-/

set_option linter.unusedSectionVars false

set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX StringsIX.Resonance StringsIX.Resonance.Opp
open Inversion.Reorder Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Product Product.ScalarQuotient Resonance.Model
open Gibbs Gibbs.Bond Gibbs.Centered
open Step61.Site.Fusion.Spin.MetricForm.Line
open scoped Matrix.Norms.L2Operator

/-- The local terms of the response satisfy the hypotheses of `analytic_local`. -/
theorem returns_of_caps {M : ℕ} {η u : ℂ} {hp : Interior M η} {b z Δ B K δ : ℝ} (h0 : Caps hp u b z Δ B K δ)
    (hg : Spin.scalar M η u ≠ 0) :
    0 < incrementCost M B K δ ∧ LocalReturns (freeExponent b z Δ) (diffF (response hp u)) (incrementCost M B K δ) δ := by
  have h1 := h0.pos
  have h2 := size_pos M
  have hB : 0 < incrementCost M B K δ := by unfold incrementCost; positivity
  refine ⟨hB, response_diffF_preserves hp u, fun k => (h0.increment hg k).1, fun k => ?_, fun k => ?_⟩
  · exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (h0.increment hg k).2
  · exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (h0.increment hg k).2

theorem centre_analytic {M : ℕ} {η u : ℂ} {hp : Interior M η} {b z Δ B K δ : ℝ} (h0 : Caps hp u b z Δ B K δ)
    (hg : Spin.scalar M η u ≠ 0) (hc : BergamaschiChen (linkTemperature b z Δ)) :
    AnalyticAt ℝ (fun b => centre hp u b Δ z) b := by
  obtain ⟨hB, hl⟩ := returns_of_caps h0 hg
  exact TraceLimit.analytic_local hl hB h0.dg hc

/-- **Real analyticity in b of d_D at every point of the strip**, D = M+2, from the two estimates of Bergamaschi and Chen. -/
theorem dLimit_analytic {M : ℕ} {t : ℝ} {phaseBit : Bool} {v : ℂ} (hi : Interior (M+1) (anisotropy t)) (hv : v.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (v.im - MetricForm.Line.phase phaseBit)) (z : ℝ)
    (hc : ∀ b, BergamaschiChen (linkTemperature b z (Real.cos t))) :
    AnalyticOnNhd ℝ (fun b => Opp.General.dLimit M hi b z v) Set.univ := by
  intro b _
  obtain ⟨B, K, δ, h⟩ := strict_caps_temp b z (Real.cos t) ha hv hi
  have hw : (⟨v.re, v.im - MetricForm.Line.phase phaseBit⟩ : ℂ) ∈ window (M+1) phaseBit t := ⟨hv, ha⟩
  have hg := window_scalar hw
  rw [parameter_eq] at hg
  have h2 := centre_analytic h.self_of_nhds hg (hc b)
  unfold Opp.General.dLimit
  rw [Opp.General.start_eq M phaseBit t]
  exact h2

open XXZ.AnnalsGibbs.TBA.Plane (phD cond_pos width phases_int row)

theorem cos_line (bit : Bool) : Real.cos (MetricForm.Line.phase bit) = MetricForm.Line.parity bit := by
  cases bit <;> simp [MetricForm.Line.phase, MetricForm.Line.parity]

/-- The phase φ_{D_j} of the table is 0 or π modulo 2π. -/
theorem phase_bit (α : ℝ) (j : ℕ) : ∃ (bit : Bool) (m : ℤ), phD α j = MetricForm.Line.phase bit + 2 * π * m := by
  obtain ⟨-, -, m, hm⟩ := phases_int α j
  rcases Int.even_or_odd' m with ⟨n, hn | hn⟩
  · exact ⟨false, n, by rw [hm, hn]; simp [MetricForm.Line.phase]; ring⟩
  · exact ⟨true, n, by rw [hm, hn]; simp [MetricForm.Line.phase]; ring⟩

/-- (3.8) and (4.17) give the admissible strip |y| < πc_j of the dimension D_j. -/
theorem admissible_row {α : ℝ} {J : ℕ} (h : Plane.Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) {M : ℕ}
    (hM : M + 2 = (row α j).u + (row α j).v) {bit : Bool} {m : ℤ} (hb : phD α j = MetricForm.Line.phase bit + 2 * π * m)
    {y : ℝ} (hy : |y| < π * (row α j).c) : PassNorm.Admissible (M+1) bit (π * α) y := by
  have hc : Real.cos (phD α j) = MetricForm.Line.parity bit := by
    rw [hb, show MetricForm.Line.phase bit + 2 * π * m = MetricForm.Line.phase bit + m * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi, cos_line]
  refine ⟨Nat.succ_pos _, fun k hk => ?_, fun k hk hkm w hw h0 => ?_⟩
  · have h3 := cond_pos h h1 h2 (k := k+1) (Nat.succ_pos _) (by omega)
    have h4 := h3.2
    rw [← h3.1, hc] at h4
    have e1 : (((row α j).u + (row α j).v : ℕ) - ((k+1 : ℕ) : ℝ)) = ((M+1-k : ℕ) : ℝ) := by
      rw [← hM, Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1] at h4
    push_cast at h4 ⊢
    nlinarith [h4]
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    have h3 := (width h h1 h2).1 k hk (by omega) n
    have h4 : |(k:ℝ) * (π * α) - π * n| = |w| := by
      rw [show (k:ℝ) * (π * α) - π * n = -w by linear_combination -hn, abs_neg]
    linarith

/-- **`RespPlane.analytic` for the function d_{D_j} of the finite chain**: for each row j of the table, Re v ≠ 0 and
|Im v - φ_{D_j}| < πc_j, the function b ↦ d_{D_j}(v; b, z) is real analytic on ℝ. -/
theorem dRow_analytic {α : ℝ} {J : ℕ} (h : Plane.Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (z : ℝ)
    (hc : ∀ b, BergamaschiChen (linkTemperature b z (Real.cos (π * α)))) :
    ∃ (M : ℕ) (bit : Bool) (hi : Interior (M+1) (anisotropy (π * α))), M + 2 = (row α j).u + (row α j).v ∧
      (∃ m : ℤ, phD α j = MetricForm.Line.phase bit + 2 * π * m) ∧ ∀ x y : ℝ, x ≠ 0 → |y| < π * (row α j).c →
        AnalyticOnNhd ℝ (fun b => Opp.General.dLimit M hi b z (x + (MetricForm.Line.phase bit + y : ℝ) * Complex.I))
          Set.univ := by
  obtain ⟨bit, m, hb⟩ := phase_bit α j
  have hu : 1 ≤ (row α j).u := Plane.u_pos α j h1
  have hv : 1 ≤ (row α j).v := (h.inv j h2).v_pos
  have hcp : 0 < (row α j).c := (h.inv j h2).c_pos
  obtain ⟨M, hM⟩ : ∃ M, M + 2 = (row α j).u + (row α j).v := ⟨(row α j).u + (row α j).v - 2, by omega⟩
  have h0 := admissible_row h h1 h2 hM hb (y := 0) (by rw [abs_zero]; positivity)
  have hi : Interior (M+1) (anisotropy (π * α)) := Product.Recovery.interior_nonzero (b := bit) h0.positive
  refine ⟨M, bit, hi, hM, ⟨m, hb⟩, fun x y hx hy => dLimit_analytic (phaseBit := bit) hi ?_ ?_ z hc⟩
  · simpa using hx
  · have e : ((x:ℂ) + (MetricForm.Line.phase bit + y : ℝ) * Complex.I).im - MetricForm.Line.phase bit = y := by simp
    rw [e]
    exact admissible_row h h1 h2 hM hb hy

#print axioms dLimit_analytic
#print axioms admissible_row
#print axioms dRow_analytic
end XXZ.AnnalsGibbs.TBA.Bridge
end
